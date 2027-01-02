package lawful

import (
	"strings"
	"testing"
)

const funcSource = `package p

//lawful:law
func Assoc[G comparable](mul func(G, G) G, a, b, c G) bool { return mul(mul(a, b), c) == mul(a, mul(b, c)) }

//lawful:law
func Comm[G comparable](mul func(G, G) G, a, b G) bool { return mul(a, b) == mul(b, a) }

type Group[G any] interface {
	Mul(a, b G) G
	One() G
}

func add(a, b int64) int64 { return a + b }

func sub(a, b int64) int64 { return a - b }

func half(a int64) int64 { return a / 2 }

func id[T any](a, b T) T { return a }

`

func TestFuncClaims(t *testing.T) {
	for _, tt := range []struct {
		name, source string
		want         []string
	}{
		{"proved", "//lawful:proof\nfunc _(a, b, c int64) bool { return Assoc(add, a, b, c) }",
			[]string{"add Assoc auto"}},
		{"two laws", "//lawful:proof\nfunc _(a, b, c int64) bool { return (Assoc(add, a, b, c)) && Comm(add, c, a) }",
			[]string{"add Assoc auto", "add Comm auto"}},
		{"explicit type argument", "//lawful:proof\nfunc _(a, b int64) bool { return Comm[int64](add, a, b) }",
			[]string{"add Comm auto"}},
		{"does not hold", "//lawful:proof\nfunc _(a, b, c int64) bool { return Assoc(sub, a, b, c) && Comm(sub, a, b) }",
			[]string{"sub Assoc: counterexample a = 0, b = 0, c = 1", "sub Comm: counterexample a = 0, b = 1"}},
		{"several functions", "//lawful:law\nfunc Same[G comparable](f, g func(G, G) G, a, b G) bool { return f(a, b) == g(a, b) }\n//lawful:proof\nfunc _(a, b int64) bool { return Same(add, sub, a, b) }",
			[]string{"add, sub Same: counterexample a = 0, b = 1"}},
		{"used by an interface law", "//lawful:law\nfunc assoc[H comparable](g Group[H], x, y, z H) bool { return Assoc(g.Mul, g.Mul(x, g.One()), y, z) }\ntype T struct{}\n//lawful:proof\nvar _ Group[int64] = T{}\nfunc (T) Mul(a, b int64) int64 { return a - b }\nfunc (T) One() int64 { return 1 }",
			[]string{"T assoc: counterexample x = 0, y = 0, z = 1"}},
		{"used by another law", "//lawful:law\nfunc Both[H comparable](op func(H, H) H, b, a, c H) bool { return Assoc(op, a, b, c) && Comm(op, b, a) }\n//lawful:proof\nfunc _(a, b, c int64) bool { return Both(add, a, b, c) }",
			[]string{"add Both auto"}},
	} {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			results := check(t, map[string]string{"p.go": funcSource + tt.source + "\n"})
			if len(results) != len(tt.want) {
				t.Fatalf("got %d results, want %d", len(results), len(tt.want))
			}
			for i, r := range results {
				got := r.Target.Impl + " " + r.Law.Name
				want, reason, failed := strings.Cut(tt.want[i], ": ")
				if !failed {
					got += map[Status]string{Failed: " failed", Auto: " auto", Manual: " manual"}[r.Status]
				}
				if got != want || failed != (r.Status == Failed) || !strings.Contains(r.Detail, reason) {
					t.Errorf("got %s (%s), want %s", got, r.Detail, tt.want[i])
				}
			}
		})
	}
}

// TestFuncClaimHandwritten checks that proofs by hand work for functions too,
// here with a law and a function of another package.
func TestFuncClaimHandwritten(t *testing.T) {
	results := check(t, map[string]string{
		"p.go":                 strings.Replace(funcSource, "func add", "func Add(a, b int64) int64 { return a + b }\n\nfunc add", 1),
		"q/q.go":               "package q\n\nimport \"p\"\n\n//lawful:proof\nfunc _(a, b int64) bool { return p.Comm(p.Add, a, b) }\n",
		"lean/Proofs/Add.lean": "import LawfulGen.Proofs.Add\nnamespace Proofs.Add\ntheorem Comm : Law.Comm := by\n  intro a b\n  simp only [Add]\n  grind\n",
	})
	if len(results) != 1 || results[0].Status != Manual || results[0].Target.Impl != "p.Add" {
		t.Errorf("got %+v", results)
	}
}

func TestFuncClaimErrors(t *testing.T) {
	claim := func(body string) string { return "//lawful:proof\nfunc _(a, b, c int64) bool { return " + body + " }" }
	for _, tt := range []struct{ name, source, want string }{
		{"repeated value", claim("Assoc(add, a, a, b)"), "must pass its own parameters"},
		{"constant value", claim("Assoc(add, a, b, 0)"), "must pass its own parameters"},
		{"computed value", claim("Assoc(add, a, b, -c)"), "must pass its own parameters"},
		{"global value", "var g int64\n" + claim("Assoc(add, a, b, g)"), "must pass its own parameters"},
		{"no law", claim("add(a, b) == c"), "needs calls of laws"},
		{"negation", claim("!Comm(add, a, b)"), "needs calls of laws"},
		{"disjunction", claim("Comm(add, a, b) || true"), "needs calls of laws"},
		{"unmarked law", "func Fake(f func(int64, int64) int64, a int64) bool { return true }\n" + claim("Fake(add, a)"), "needs calls of laws"},
		{"interface law", "//lawful:law\nfunc one[G comparable](g Group[G], a G) bool { return g.Mul(g.One(), a) == a }\n" + claim("one(nil, a)"), "needs calls of laws"},
		{"named", "//lawful:proof\nfunc f(a, b int64) bool { return Comm(add, a, b) }", "needs the form"},
		{"generic claim", "//lawful:proof\nfunc _[T comparable](a, b T) bool { return Comm(id[T], a, b) }", "needs the form"},
		{"statements", "//lawful:proof\nfunc _(a, b int64) bool { if a < b { return true }; return Comm(add, a, b) }", "needs the form"},
		{"generic function", claim("Comm(id[int64], a, b)"), "only non-generic package-level functions"},
		{"function literal", claim("Comm(func(a, b int64) int64 { return a }, a, b)"), "only non-generic package-level functions"},
		{"function parameter", "//lawful:proof\nfunc _(f func(int64, int64) int64, a, b int64) bool { return Comm(f, a, b) }", "only non-generic package-level functions"},
		{"function variable", "var v = add\n" + claim("Comm(v, a, b)"), "only non-generic package-level functions"},
		{"unsupported body", "//lawful:law\nfunc Zero(f func(int64) int64, a int64) bool { return f(a) == 0 }\n" + claim("Zero(half, a)"), "half: operator / is not supported"},
		{"same law twice", claim("Comm(add, a, b) && Comm(sub, a, b)"), "two laws are named Comm"},
		{"same proof name", claim("Comm(add, a, b)") + "\n" + claim("Assoc(add, a, b, c)"), "Proofs.Add is already used"},
		{"recursive law", "//lawful:law\nfunc Loop(f func(int64) int64, a int64) bool { return Loop(f, a) }\nfunc neg(a int64) int64 { return -a }\n" + claim("Loop(neg, a)"), "law Loop calls itself"},
		{"law passes a global function", "//lawful:law\nfunc Bad(f func(int64) int64, a int64) bool { return Comm(add, a, f(a)) }\nfunc neg(a int64) int64 { return -a }\n" + claim("Bad(neg, a)"), "must be a method of the interface parameter or a function parameter"},
		{"interface and function", "//lawful:law\nfunc Mix[G comparable](g Group[G], f func(G) G, a G) bool { return f(a) == a }", "cannot have both"},
		{"float", "func fadd(a, b float64) float64 { return a + b }\n//lawful:proof\nfunc _(a, b float64) bool { return Comm(fadd, a, b) }", "type float64 is not supported"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			_, err := Load(project(t, map[string]string{"p.go": funcSource + tt.source + "\n"}), "./...")
			if err == nil || !strings.Contains(err.Error(), tt.want) {
				t.Errorf("got %v, want %q", err, tt.want)
			}
		})
	}
}
