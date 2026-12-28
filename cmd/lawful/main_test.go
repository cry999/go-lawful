package main

import (
	"go/token"
	"strings"
	"testing"

	lawful "github.com/cry999/go-lawful"
)

func TestReport(t *testing.T) {
	target := &lawful.Target{Impl: "T", Pos: token.Position{Filename: "t.go", Line: 9, Column: 5}}
	law := func(name string, line int) *lawful.Law {
		return &lawful.Law{Func: lawful.Func{Name: name}, Pos: token.Position{Filename: "laws.go", Line: line, Column: 1}}
	}
	passed := lawful.Result{Target: target, Law: law("one", 3), Status: lawful.Auto}
	failed := lawful.Result{Target: target, Law: law("assoc", 6), Detail: "does not hold: counterexample a = 1"}

	var stdout, stderr strings.Builder
	if code := report(&stdout, &stderr, []lawful.Result{passed, failed}); code != 1 {
		t.Errorf("exit code %d, want 1", code)
	}
	if want := "ok    T one (automatic)\nFAIL  T assoc\n"; stdout.String() != want {
		t.Errorf("stdout %q, want %q", stdout.String(), want)
	}
	if want := "\n1 of 2 laws are not proved:\nt.go:9:5: T assoc (law at laws.go:6:1): does not hold: counterexample a = 1\n"; stderr.String() != want {
		t.Errorf("stderr %q, want %q", stderr.String(), want)
	}

	stdout.Reset()
	stderr.Reset()
	if code := report(&stdout, &stderr, []lawful.Result{passed}); code != 0 || stderr.String() != "" {
		t.Errorf("exit code %d and stderr %q, want 0 and nothing", code, stderr.String())
	}
}
