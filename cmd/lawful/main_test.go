package main

import (
	"go/token"
	"strings"
	"testing"

	lawful "github.com/cry999/go-lawful"
)

func TestReport(t *testing.T) {
	law := func(structure, name string, line int) *lawful.Law {
		return &lawful.Law{Func: lawful.Func{Name: name}, Structure: structure, Pos: token.Position{Filename: "laws.go", Line: line, Column: 1}}
	}
	assoc, inv := law("Monoid", "assoc", 3), law("Group", "inv", 6)
	monoid := lawful.Structure{Name: "Monoid", Laws: []*lawful.Law{assoc}}
	group := lawful.Structure{Name: "Group", Laws: []*lawful.Law{inv, assoc}}
	target := func(impl string, line int, s ...lawful.Structure) *lawful.Target {
		return &lawful.Target{Impl: impl, Structures: s, Laws: s[0].Laws, Pos: token.Position{Filename: "t.go", Line: line, Column: 5}}
	}
	comm, idem := law("", "Comm", 9), law("", "Idem", 12)
	fn := &lawful.Target{Impl: "add", Laws: []*lawful.Law{comm, idem}, Pos: token.Position{Filename: "f.go", Line: 1, Column: 1}}
	sub := law("Magma", "sub", 20)
	sub.Needed = []token.Position{{Filename: "u.go", Line: 4, Column: 1}, {Filename: "u.go", Line: 7, Column: 1}}
	used := target("T", 9, lawful.Structure{Name: "Magma", Laws: []*lawful.Law{sub}})
	const why = "does not hold: counterexample a = 1"
	// results gives every law of t the status Auto, except those that fail.
	results := func(t *lawful.Target, fail ...*lawful.Law) (rs []lawful.Result) {
		for _, l := range t.Laws {
			r := lawful.Result{Target: t, Law: l, Status: lawful.Auto}
			for _, f := range fail {
				if f == l {
					r.Status, r.Detail = lawful.Failed, why
				}
			}
			rs = append(rs, r)
		}
		return rs
	}
	for _, tt := range []struct {
		name           string
		results        []lawful.Result
		color          bool
		stdout, stderr string
	}{
		{"all proved", results(target("T", 9, group, monoid)), true, "T satisfies Group, Monoid\n", ""},
		{"own law fails", results(target("T", 9, group, monoid), inv), false, "T satisfies Monoid\n",
			"t.go:9:5: T: Group.inv is not proved\n\tlaw at laws.go:6:1: " + why + "\n"},
		{"embedded law fails", results(target("T", 9, group, monoid), assoc), true, "",
			"\x1b[31mt.go:9:5: T: Monoid.assoc is not proved\x1b[0m\n\tlaw at laws.go:3:1: " + why + "\n"},
		{"two proofs for a type", append(results(target("T", 9, monoid)), results(target("T", 12, group, monoid))...), false, "T satisfies Monoid, Group\n", ""},
		{"used twice", results(used, sub), false, "",
			"u.go:4:1: T: Magma.sub is not proved\n\tlaw at laws.go:20:1: " + why + "\n\talso needed at u.go:7:1\n"},
		{"functions", results(fn, idem), false, "add satisfies Comm\n",
			"f.go:1:1: add: Idem is not proved\n\tlaw at laws.go:12:1: " + why + "\n"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			var stdout, stderr strings.Builder
			code := report(&stdout, &stderr, tt.results, tt.color)
			if want := min(len(tt.stderr), 1); code != want {
				t.Errorf("exit code %d, want %d", code, want)
			}
			if stdout.String() != tt.stdout {
				t.Errorf("stdout %q, want %q", stdout.String(), tt.stdout)
			}
			if stderr.String() != tt.stderr {
				t.Errorf("stderr %q, want %q", stderr.String(), tt.stderr)
			}
		})
	}
}
