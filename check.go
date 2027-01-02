package lawful

import (
	"context"
	_ "embed"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"sync"
	"time"
)

//go:embed checker.lean
var checkerSource string

// Status says how a law was established.
type Status int

const (
	Failed Status = iota
	Auto          // proved by Lean's automation
	Manual        // proved by hand
)

// Result is the outcome for one law of one target.
type Result struct {
	Target *Target
	Law    *Law
	Status Status
	Detail string // why it failed
}

// leanTimeout limits each run of Lean. Tests shorten it.
var leanTimeout = 60 * time.Second

var errTimeout = errors.New("timed out")

// Check requires a proof for every law of every target. It generates the Lean
// definitions afresh from the targets and never trusts those on disk.
// An error means that checking itself could not be carried out.
func Check(ctx context.Context, targets []*Target) ([]Result, error) {
	groups := map[string][]*Target{}
	for _, t := range targets {
		groups[t.LeanDir] = append(groups[t.LeanDir], t)
	}
	var results []Result
	for _, dir := range sortedKeys(groups) {
		r, err := checkGroup(ctx, dir, groups[dir])
		if err != nil {
			return nil, err
		}
		results = append(results, r...)
	}
	return results, nil
}

func checkGroup(ctx context.Context, leanDir string, targets []*Target) ([]Result, error) {
	tmp, err := os.MkdirTemp("", "lawful-")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(tmp)
	w := &workspace{dir: tmp, leanDir: leanDir, built: map[string]error{}}

	// If Lean comes from elan, its first run downloads Lean itself.
	if out, err := w.run(ctx, "lean", "--version"); errors.Is(err, errTimeout) {
		return nil, fmt.Errorf("Lean is not ready: %w\nelan may still be downloading it; run `lean --version` until it prints a version, then try again\n%s", err, out)
	} else if err != nil {
		return nil, fmt.Errorf("cannot run Lean: %w\n%s", err, out)
	}
	for _, t := range targets {
		if out, err := w.compile(ctx, t.GenModule(), t.Generate()); errors.Is(err, errTimeout) || ctx.Err() != nil {
			return nil, fmt.Errorf("%s: compiling the generated Lean: %w\n%s", t.Pos, err, out)
		} else if err != nil {
			return nil, fmt.Errorf("%s: generated Lean does not compile (a bug in lawful): %w\n%s", t.Pos, err, out)
		}
	}
	if err := w.write("checker.lean", checkerSource); err != nil {
		return nil, err
	}

	results := make([][]Result, len(targets))
	for i, t := range targets {
		if results[i], err = w.manual(ctx, t); err != nil {
			return nil, err
		}
	}
	// Laws without a handwritten proof are independent of each other.
	var wg sync.WaitGroup
	slots := make(chan struct{}, runtime.GOMAXPROCS(0))
	errs := make(chan error, 1)
	for i := range results {
		for j := range results[i] {
			r := &results[i][j]
			if r.Status != Failed || r.Detail != "" {
				continue
			}
			wg.Go(func() {
				slots <- struct{}{}
				defer func() { <-slots }()
				if err := w.auto(ctx, r); err != nil {
					select {
					case errs <- err:
					default:
					}
				}
			})
		}
	}
	wg.Wait()
	select {
	case err := <-errs:
		return nil, err
	default:
	}
	var all []Result
	for _, r := range results {
		all = append(all, r...)
	}
	if err := w.replay(ctx); err != nil {
		return nil, err
	}
	return all, nil
}

// workspace is a temporary directory of Lean sources and compiled modules.
type workspace struct {
	dir     string
	leanDir string
	built   map[string]error // handwritten modules, by name
}

func (w *workspace) write(name, content string) error {
	path := filepath.Join(w.dir, name)
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return err
	}
	return os.WriteFile(path, []byte(content), 0o644)
}

func moduleFile(module string) string {
	return strings.NewReplacer(".", "/", "«", "", "»", "").Replace(module)
}

func (w *workspace) run(ctx context.Context, name string, args ...string) (string, error) {
	parent := ctx
	ctx, cancel := context.WithTimeout(ctx, leanTimeout)
	defer cancel()
	cmd := exec.CommandContext(ctx, name, args...)
	cmd.Dir = w.dir
	cmd.Env = append(os.Environ(), "LEAN_PATH="+w.dir)
	var stderr strings.Builder
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if parent.Err() != nil {
		err = parent.Err()
	} else if ctx.Err() != nil {
		err = fmt.Errorf("%s %w after %s", name, errTimeout, leanTimeout)
	}
	return string(out) + stderr.String(), err
}

// compile builds one module and returns Lean's messages.
func (w *workspace) compile(ctx context.Context, module, source string) (string, error) {
	file := moduleFile(module)
	if err := w.write(file+".lean", source); err != nil {
		return "", err
	}
	return w.run(ctx, "lean", "--json", "-o", file+".olean", file+".lean")
}

var importRE = regexp.MustCompile(`(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Proofs\.[\w.]+)`)

// buildManual compiles a handwritten module and those it imports. Imports that
// it fails to find make Lean fail, so a miss here cannot hide a problem.
func (w *workspace) buildManual(ctx context.Context, module string) error {
	if err, done := w.built[module]; done {
		return err
	}
	w.built[module] = fmt.Errorf("import cycle through %s", module)
	err := func() error {
		source, err := os.ReadFile(filepath.Join(w.leanDir, moduleFile(module)+".lean"))
		if err != nil {
			return err
		}
		for _, m := range importRE.FindAllStringSubmatch(string(source), -1) {
			if err := w.buildManual(ctx, m[1]); err != nil {
				return err
			}
		}
		if out, err := w.compile(ctx, module, string(source)); err != nil {
			return errors.New(w.messages(out, err))
		}
		return nil
	}()
	w.built[module] = err
	return err
}

// messages renders Lean's errors with the paths of the user's own files.
func (w *workspace) messages(out string, err error) string {
	var lines []string
	for line := range strings.Lines(out) {
		var m struct {
			Severity, FileName, Data string
			Pos                      struct{ Line, Column int }
		}
		if json.Unmarshal([]byte(line), &m) != nil {
			lines = append(lines, strings.TrimSpace(line))
		} else if m.Severity == "error" {
			lines = append(lines, fmt.Sprintf("%s:%d:%d: %s", filepath.Join(w.leanDir, m.FileName), m.Pos.Line, m.Pos.Column+1, m.Data))
		}
	}
	if len(lines) == 0 {
		return err.Error()
	}
	return strings.Join(lines, "\n")
}

// manual judges the handwritten proofs of a target. Results that it leaves
// without a detail have none and are open to automation.
func (w *workspace) manual(ctx context.Context, t *Target) ([]Result, error) {
	results := make([]Result, len(t.Laws))
	for i, law := range t.Laws {
		results[i] = Result{Target: t, Law: law}
	}
	if _, err := os.Stat(filepath.Join(w.leanDir, moduleFile(t.Module)+".lean")); errors.Is(err, os.ErrNotExist) {
		return results, nil
	}
	if err := w.buildManual(ctx, t.Module); err != nil {
		for i := range results {
			results[i].Detail = "the handwritten proofs do not compile"
		}
		results[0].Detail += ":\n" + err.Error()
		if t.Impl != "" && len(t.Structures) > 0 && !t.Declared {
			results[0].Detail += fmt.Sprintf("\nif they prove laws that are not needed here, declare those next to the type: var _ Interface = %s{}", t.Impl)
		}
		return results, nil
	}
	var pairs []string
	for _, law := range t.Laws {
		pairs = append(pairs, t.statement(law), t.theorem(law))
	}
	verdicts, err := w.verdicts(ctx, t.GenModule(), t.Module, pairs)
	if err != nil {
		return nil, err
	}
	for i, v := range verdicts {
		if v == "ok" {
			results[i].Status = Manual
		} else if v != "absent" {
			results[i].Detail = strings.TrimPrefix(v, "bad ")
		}
	}
	return results, nil
}

func (w *workspace) verdicts(ctx context.Context, gen, proofs string, pairs []string) ([]string, error) {
	out, err := w.run(ctx, "lean", append([]string{"--run", "checker.lean", gen, proofs}, pairs...)...)
	if err != nil {
		return nil, fmt.Errorf("checking %s: %w\n%s", proofs, err, out)
	}
	lines := strings.Split(strings.TrimSpace(out), "\n")
	if len(lines) != len(pairs)/2 {
		return nil, fmt.Errorf("checking %s: unexpected output:\n%s", proofs, out)
	}
	for _, l := range lines {
		if l != "ok" && l != "absent" && !strings.HasPrefix(l, "bad ") {
			return nil, fmt.Errorf("checking %s: unexpected output:\n%s", proofs, out)
		}
	}
	return lines, nil
}

// auto tries to prove a law, and looks for a counterexample if it cannot.
func (w *workspace) auto(ctx context.Context, r *Result) error {
	t, law := r.Target, r.Law
	module := t.autoModule(law)
	if _, err := w.compile(ctx, module, t.autoProof(law)); err == nil {
		v, err := w.verdicts(ctx, t.GenModule(), module, []string{t.statement(law), module})
		if err != nil {
			return err
		}
		if v[0] == "ok" {
			r.Status = Auto
			return nil
		}
	}
	base := moduleFile(module)
	if err := w.write(base+"_search.lean", t.search(law)); err != nil {
		return err
	}
	out, err := w.run(ctx, "lean", "--run", base+"_search.lean")
	if err != nil {
		return fmt.Errorf("searching for a counterexample to %s: %w\n%s", law.Name, err, out)
	}
	if out = strings.TrimSpace(out); out != "" {
		r.Detail = "does not hold: counterexample " + out
		return nil
	}
	if err := w.write(base+"_bits.lean", t.bitProof(law)); err != nil {
		return err
	}
	out, err = w.run(ctx, "lean", base+"_bits.lean")
	if _, found, ok := strings.Cut(out, "The prover found a counterexample, consider the following assignment:\n"); err != nil && ok {
		r.Detail = "does not hold: counterexample " + strings.Join(strings.Split(strings.TrimSpace(found), "\n"), ", ")
		return nil
	}
	r.Detail = "Lean could not prove it automatically"
	if err == nil {
		r.Detail += " (a SAT solver says that it holds)"
	} else {
		r.Detail += ", and no counterexample was found"
	}
	r.Detail += fmt.Sprintf("; prove it in %s:\n%s", filepath.Join(w.leanDir, moduleFile(t.Module)+".lean"), t.skeleton(law))
	return nil
}

// skeleton is the start of a handwritten proof.
func (t *Target) skeleton(law *Law) string {
	return fmt.Sprintf("\timport %s\n\tnamespace %s\n\ttheorem %s : Law.%[3]s := by\n\t  %s\n\t  sorry",
		t.GenModule(), t.Module, quote(law.Name), strings.ReplaceAll(t.unfold(law), "_root_."+t.Module+".", ""))
}

// replay sends every compiled declaration through the Lean kernel again, which
// catches modules that added declarations behind its back.
func (w *workspace) replay(ctx context.Context) error {
	var roots []string
	for _, root := range []string{"LawfulGen", "Proofs", "LawfulAuto"} {
		found := false
		filepath.WalkDir(filepath.Join(w.dir, root), func(path string, _ os.DirEntry, err error) error {
			found = found || err == nil && strings.HasSuffix(path, ".olean")
			return nil
		})
		if found {
			roots = append(roots, root)
		}
	}
	if out, err := w.run(ctx, "leanchecker", roots...); err != nil {
		return fmt.Errorf("the Lean kernel rejected a compiled proof: %w\n%s", err, out)
	}
	return nil
}
