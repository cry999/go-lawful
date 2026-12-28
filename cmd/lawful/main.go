// Command lawful checks that Go types satisfy the laws of their interfaces.
//
//	lawful check [packages]   prove every law, or fail
//	lawful gen   [packages]   write the Lean definitions for handwritten proofs
package main

import (
	"context"
	"fmt"
	"go/token"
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
	if len(args) == 0 || args[0] != "check" && args[0] != "gen" {
		fmt.Fprint(os.Stderr, usage)
		return 2
	}
	patterns := args[1:]
	if len(patterns) == 0 {
		patterns = []string{"./..."}
	}
	fail := func(err error) int {
		fmt.Fprintln(os.Stderr, err)
		return 1
	}
	if _, err := exec.LookPath("lean"); err != nil {
		return fail(fmt.Errorf("lean is not on PATH; install it from https://lean-lang.org: %w", err))
	}
	targets, err := lawful.Load("", patterns...)
	if err != nil {
		return fail(err)
	}
	if len(targets) == 0 {
		return fail(fmt.Errorf("no //lawful:proof found in %s", strings.Join(patterns, " ")))
	}
	if args[0] == "gen" {
		files, err := lawful.WriteFiles(targets)
		for _, f := range files {
			fmt.Println(f)
		}
		if err != nil {
			return fail(err)
		}
		return 0
	}
	cwd, _ := os.Getwd()
	short := func(pos token.Position) token.Position {
		if rel, err := filepath.Rel(cwd, pos.Filename); err == nil && filepath.IsLocal(rel) {
			pos.Filename = rel
		}
		return pos
	}
	results, err := lawful.Check(ctx, targets)
	if err != nil {
		return fail(err)
	}
	failed := 0
	for _, r := range results {
		switch r.Status {
		case lawful.Auto:
			fmt.Printf("ok    %s %s (automatic)\n", r.Target.Impl, r.Law.Name)
		case lawful.Manual:
			fmt.Printf("ok    %s %s (handwritten)\n", r.Target.Impl, r.Law.Name)
		default:
			failed++
			fmt.Fprintf(os.Stderr, "%s: %s: law %s of %s (%s): %s\n",
				short(r.Target.Pos), r.Target.Impl, r.Law.Name, r.Target.Interface, short(r.Law.Pos), r.Detail)
		}
	}
	if failed > 0 {
		fmt.Fprintf(os.Stderr, "%d of %d laws are not proved\n", failed, len(results))
		return 1
	}
	return 0
}
