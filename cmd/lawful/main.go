// Command lawful checks that Go types and functions satisfy their laws.
//
//	lawful check [packages]   prove every law, or fail
//	lawful gen   [packages]   write the Lean definitions for handwritten proofs
package main

import (
	"context"
	"fmt"
	"go/token"
	"io"
	"os"
	"os/exec"
	"os/signal"
	"path/filepath"
	"slices"
	"strings"

	lawful "github.com/cry999/go-lawful"
)

const usage = `usage:
  lawful check [packages]   prove every law, or fail
  lawful gen   [packages]   write the Lean definitions for handwritten proofs
`

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	defer stop()
	os.Exit(run(ctx, os.Args[1:]))
}

func run(ctx context.Context, args []string) int {
	var command string
	if len(args) > 0 {
		command, args = args[0], args[1:]
	}
	switch command {
	case "check":
		return check(ctx, args)
	case "gen":
		return gen(args)
	default:
		fmt.Fprint(os.Stderr, usage)
		return 2
	}
}

func fail(err error) int {
	fmt.Fprintln(os.Stderr, err)
	return 1
}

func check(ctx context.Context, patterns []string) int {
	targets, err := load(patterns)
	if err != nil {
		return fail(err)
	}
	results, err := lawful.Check(ctx, targets)
	if err != nil {
		return fail(err)
	}
	return report(os.Stdout, os.Stderr, results, useColor(os.Stderr))
}

func gen(patterns []string) int {
	targets, err := load(patterns)
	if err != nil {
		return fail(err)
	}
	files, err := lawful.WriteFiles(targets)
	for _, f := range files {
		fmt.Println(f)
	}
	if err != nil {
		return fail(err)
	}
	return 0
}

// load reads the targets in the packages, which default to ./... .
func load(patterns []string) ([]*lawful.Target, error) {
	if len(patterns) == 0 {
		patterns = []string{"./..."}
	}
	if _, err := exec.LookPath("lean"); err != nil {
		return nil, fmt.Errorf("lean is not on PATH; install it from https://lean-lang.org: %w", err)
	}
	targets, err := lawful.Load("", patterns...)
	if err == nil && len(targets) == 0 {
		err = fmt.Errorf("nothing claims any laws in %s: found no type argument whose constraint has laws, no var _ Interface = Type{} and no //lawful:proof", strings.Join(patterns, " "))
	}
	return targets, err
}

// report prints what each type or function satisfies to stdout. If any law is
// not proved, it then prints which and why to stderr, and returns 1.
func report(stdout, stderr io.Writer, results []lawful.Result, color bool) int {
	type subject struct{ dir, name string }
	var subjects []subject
	satisfied := map[subject][]string{}
	var failed []lawful.Result
	for len(results) > 0 {
		t := results[0].Target
		proved := map[*lawful.Law]bool{}
		n := 0
		for ; n < len(results) && results[n].Target == t; n++ {
			if r := results[n]; r.Status == lawful.Failed {
				failed = append(failed, r)
			} else {
				proved[r.Law] = true
			}
		}
		// Several proofs may be about one type.
		s := subject{filepath.Dir(t.Pos.Filename), t.Impl}
		if !slices.Contains(subjects, s) {
			subjects = append(subjects, s)
		}
		for _, name := range satisfies(t, proved) {
			if !slices.Contains(satisfied[s], name) {
				satisfied[s] = append(satisfied[s], name)
			}
		}
		results = results[n:]
	}
	for _, s := range subjects {
		if names := satisfied[s]; len(names) > 0 {
			fmt.Fprintf(stdout, "%s satisfies %s\n", s.name, strings.Join(names, ", "))
		}
	}
	for _, r := range failed {
		law := r.Law.Name
		if r.Law.Structure != "" {
			law = r.Law.Structure + "." + law
		}
		needed := r.Law.Needed
		if len(needed) == 0 {
			needed = []token.Position{r.Target.Pos}
		}
		line := fmt.Sprintf("%s: %s: %s is not proved", short(needed[0]), r.Target.Impl, law)
		if color {
			line = "\x1b[31m" + line + "\x1b[0m"
		}
		fmt.Fprintf(stderr, "%s\n\tlaw at %s: %s\n", line, short(r.Law.Pos), r.Detail)
		for _, pos := range needed[1:] {
			fmt.Fprintf(stderr, "\talso needed at %s\n", short(pos))
		}
	}
	if len(failed) > 0 {
		return 1
	}
	return 0
}

// satisfies names the structures whose laws are all proved, or for functions
// the proved laws themselves.
func satisfies(t *lawful.Target, proved map[*lawful.Law]bool) []string {
	var names []string
	for _, s := range t.Structures {
		if !slices.ContainsFunc(s.Laws, func(l *lawful.Law) bool { return !proved[l] }) {
			names = append(names, s.Name)
		}
	}
	for _, l := range t.Laws {
		if l.Structure == "" && proved[l] {
			names = append(names, l.Name)
		}
	}
	return names
}

// useColor reports whether f is a terminal whose user has not opted out of
// color. See https://no-color.org.
func useColor(f *os.File) bool {
	if os.Getenv("NO_COLOR") != "" || os.Getenv("TERM") == "dumb" {
		return false
	}
	info, err := f.Stat()
	return err == nil && info.Mode()&os.ModeCharDevice != 0
}

// short makes a file name relative if it is under the working directory.
func short(pos token.Position) token.Position {
	cwd, err := os.Getwd()
	if err != nil {
		return pos
	}
	if rel, err := filepath.Rel(cwd, pos.Filename); err == nil && filepath.IsLocal(rel) {
		pos.Filename = rel
	}
	return pos
}
