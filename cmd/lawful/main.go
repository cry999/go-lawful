// Command lawful checks that Go types satisfy the laws of their interfaces.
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
	return report(os.Stdout, os.Stderr, results)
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
		err = fmt.Errorf("no //lawful:proof found in %s", strings.Join(patterns, " "))
	}
	return targets, err
}

// report prints one line per law to stdout. If any law failed, it then prints
// where and why to stderr, and returns 1.
func report(stdout, stderr io.Writer, results []lawful.Result) int {
	var failed []lawful.Result
	for _, r := range results {
		switch r.Status {
		case lawful.Auto:
			fmt.Fprintf(stdout, "ok    %s %s (automatic)\n", r.Target.Impl, r.Law.Name)
		case lawful.Manual:
			fmt.Fprintf(stdout, "ok    %s %s (handwritten)\n", r.Target.Impl, r.Law.Name)
		default:
			failed = append(failed, r)
			fmt.Fprintf(stdout, "FAIL  %s %s\n", r.Target.Impl, r.Law.Name)
		}
	}
	if len(failed) == 0 {
		return 0
	}
	fmt.Fprintf(stderr, "\n%d of %d laws are not proved:\n", len(failed), len(results))
	for _, r := range failed {
		fmt.Fprintf(stderr, "%s: %s %s (law at %s): %s\n",
			short(r.Target.Pos), r.Target.Impl, r.Law.Name, short(r.Law.Pos), r.Detail)
	}
	return 1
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
