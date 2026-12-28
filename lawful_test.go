package lawful

import (
	"context"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/cry999/go-lawful/testdata/ops"
)

const groupSource = `package p

type Group interface {
	Mul(a, b int64) int64
	One() int64
}

//lawful:law
func assoc(g Group, a, b, c int64) bool { return g.Mul(g.Mul(a, b), c) == g.Mul(a, g.Mul(b, c)) }

//lawful:law
func leftOne(g Group, a int64) bool { return g.Mul(g.One(), a) == a }

type T struct{}

//lawful:proof
var _ Group = T{}

func (T) One() int64 { return 0 }
`

const addMethod = "func (T) Mul(a, b int64) int64 { return a + b }\n"

// project writes a Go module and returns its directory.
func project(t *testing.T, files map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	files["go.mod"] = "module p\n\ngo 1.26\n"
	for name, content := range files {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

func needLean(t *testing.T) {
	t.Helper()
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("lean is not on PATH")
	}
}

func check(t *testing.T, files map[string]string) []Result {
	t.Helper()
	needLean(t)
	targets, err := Load(project(t, files), "./...")
	if err != nil {
		t.Fatal(err)
	}
	results, err := Check(context.Background(), targets)
	if err != nil {
		t.Fatal(err)
	}
	return results
}

// TestCheck compares outcomes, written as "law status" or "law: part of the
// reason for failure".
func TestCheck(t *testing.T) {
	const header = "import LawfulGen.Proofs.T\nnamespace Proofs.T\n"
	const goodAssoc = "theorem assoc : Law.assoc := by\n  intro a b c\n  simp only [Mul]\n  grind\n"
	add := groupSource + addMethod
	for _, tt := range []struct {
		name  string
		files map[string]string
		want  []string
	}{
		{"automatic", map[string]string{"p.go": add}, []string{"assoc auto", "leftOne auto"}},
		{"subtraction", map[string]string{"p.go": groupSource + "func (T) Mul(a, b int64) int64 { return a - b }\n"},
			[]string{"assoc: counterexample a = 0, b = 0, c = 1", "leftOne: counterexample a = 1"}},
		{"rare counterexample", map[string]string{"p.go": groupSource + "func (T) Mul(a, b int64) int64 {\n\tif b == 123456789 {\n\t\treturn 0\n\t}\n\treturn a + b\n}\n"},
			[]string{"assoc: counterexample", "leftOne: counterexample a = 123456789"}},
		{"handwritten", map[string]string{"p.go": add, "lean/Proofs/T.lean": header + goodAssoc},
			[]string{"assoc manual", "leftOne auto"}},
		{"handwritten with import", map[string]string{"p.go": add,
			"lean/Proofs/Util.lean": "theorem util (a b c : Int64) : a + b + c = a + (b + c) := by grind\n",
			"lean/Proofs/T.lean":    "import Proofs.Util\n" + header + "theorem assoc : Law.assoc := util\n"},
			[]string{"assoc manual", "leftOne auto"}},
		{"sorry", map[string]string{"p.go": add, "lean/Proofs/T.lean": header + "theorem assoc : Law.assoc := sorry\n"},
			[]string{"assoc: uses sorry", "leftOne auto"}},
		{"axiom", map[string]string{"p.go": add, "lean/Proofs/T.lean": header + "axiom cheat : False\ntheorem assoc : Law.assoc := cheat.elim\n"},
			[]string{"assoc: axioms that are not allowed", "leftOne auto"}},
		{"axiom as proof", map[string]string{"p.go": add, "lean/Proofs/T.lean": header + "axiom assoc : Law.assoc\n"},
			[]string{"assoc: axioms that are not allowed", "leftOne auto"}},
		{"native code", map[string]string{"p.go": add, "lean/Proofs/T.lean": "import Std.Tactic.BVDecide\n" + header + "theorem assoc : Law.assoc := by\n  simp only [Law.assoc, Mul]\n  bv_decide\n"},
			[]string{"assoc: axioms that are not allowed", "leftOne auto"}},
		{"other statement", map[string]string{"p.go": add, "lean/Proofs/T.lean": header + "theorem assoc : True := trivial\n"},
			[]string{"assoc: does not prove", "leftOne auto"}},
		{"broken proof", map[string]string{"p.go": add, "lean/Proofs/T.lean": header + "theorem assoc : Law.assoc := rfl\n"},
			[]string{"assoc: T.lean:3:30", "leftOne: do not compile"}},
		{"stale generated file", map[string]string{"p.go": groupSource + "func (T) Mul(a, b int64) int64 { return a - b }\n",
			"lean/LawfulGen/Proofs/T.lean": "def Proofs.T.Law.assoc : Prop := True\n"},
			[]string{"assoc: counterexample", "leftOne: counterexample"}},
		{"embedded interface", map[string]string{"p.go": strings.Replace(add, "var _ Group = T{}",
			"var _ Outer[int64] = T{}\n\ntype Outer[G any] interface {\n\tGroup\n\tInv(a G) G\n}\n\n//lawful:law\nfunc inv[G comparable](o Outer[G], a G) bool { return o.Inv(o.Inv(a)) == a }\n\nfunc (T) Inv(a int64) int64 { return a + 1 }", 1)},
			[]string{"inv: counterexample a = 0", "assoc auto", "leftOne auto"}},
	} {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			results := check(t, tt.files)
			if len(results) != len(tt.want) {
				t.Fatalf("got %d results, want %d", len(results), len(tt.want))
			}
			for i, r := range results {
				got := r.Law.Name + map[Status]string{Auto: " auto", Manual: " manual", Failed: ": " + r.Detail}[r.Status]
				law, reason, failed := strings.Cut(tt.want[i], ": ")
				if failed && (!strings.HasPrefix(got, law+": ") || !strings.Contains(got, reason)) || !failed && got != tt.want[i] {
					t.Errorf("got %q, want %q", got, tt.want[i])
				}
			}
		})
	}
}

// TestKernelReplay checks that a proof file cannot add a false theorem without
// going through the kernel.
func TestKernelReplay(t *testing.T) {
	needLean(t)
	targets, err := Load(project(t, map[string]string{
		"p.go": groupSource + "func (T) Mul(a, b int64) int64 { return a - b }\n",
		"lean/Proofs/T.lean": `import Lean
import LawfulGen.Proofs.T
open Lean Elab Command
elab "cheat " n:ident s:ident : command => liftCoreM do
  let d := Declaration.thmDecl { name := n.getId, levelParams := [], type := mkConst s.getId, value := mkConst ` + "``True.intro" + ` }
  withOptions (debug.skipKernelTC.set · true) (addDecl d)
cheat Proofs.T.assoc Proofs.T.Law.assoc
cheat Proofs.T.leftOne Proofs.T.Law.leftOne
`}), "./...")
	if err != nil {
		t.Fatal(err)
	}
	if r, err := Check(context.Background(), targets); err == nil || !strings.Contains(err.Error(), "kernel rejected") {
		t.Errorf("got %+v, %v; want a rejection by the kernel", r, err)
	}
}

func TestLoadErrors(t *testing.T) {
	method := func(body string) string { return groupSource + "func (T) Mul(a, b int64) int64 { " + body + " }\n" }
	edit := func(old, new string) string {
		if !strings.Contains(groupSource, old) {
			t.Fatalf("%q is not in the source", old)
		}
		return strings.Replace(groupSource, old, new, 1) + addMethod
	}
	for _, tt := range []struct{ name, source, want string }{
		{"loop", method("for a < b { a++ }; return a"), "p.go:20:34: T.Mul: a loop is not supported"},
		{"assignment", method("c := a; return c"), "an assignment is not supported"},
		{"division", method("return a / b"), "operator / is not supported"},
		{"remainder", method("return a % b"), "operator % is not supported"},
		{"shift", method("return a << 1"), "operator << is not supported"},
		{"call", method("return T{}.Mul(a, b)"), "function calls are not supported"},
		{"conversion", method("return int64(int8(a))"), "function calls are not supported"},
		{"if init", method("if c := a; c < b { return a }; return b"), "init statement"},
		{"panic", method("panic(a)"), "not supported"},
		{"global", method("return a + g") + "var g int64\n", "g is not a parameter or a constant"},
		{"named result", groupSource + "func (T) Mul(a, b int64) (r int64) { return r }\n", "r is not a parameter"},
		{"bare return", groupSource + "func (T) Mul(a, b int64) (r int64) { return }\n", "return without a value"},
		{"pointer receiver value", edit("Group = T{}", "Group = &T{}"), "not pointers"},
		{"promoted method", strings.Replace(groupSource, "type T struct{}", "type T struct{ U }\ntype U struct{}", 1) + "func (U) Mul(a, b int64) int64 { return a + b }\n", "not promoted"},
		{"float", strings.ReplaceAll(groupSource, "int64", "float64") + strings.ReplaceAll(addMethod, "int64", "float64"), "type float64 is not supported"},
		{"int", strings.ReplaceAll(groupSource, "int64", "int") + strings.ReplaceAll(addMethod, "int64", "int"), "type int is not supported"},
		{"no laws", strings.ReplaceAll(groupSource, "//lawful:law\n", "") + addMethod, "Group has no laws"},
		{"misplaced law", edit("type T struct{}", "//lawful:law\ntype T struct{}"), "must be in the doc comment of a function"},
		{"detached law", edit("//lawful:law\nfunc leftOne", "//lawful:law\n\nfunc leftOne"), "must be in the doc comment of a function"},
		{"unknown directive", edit("//lawful:law\nfunc leftOne", "//lawful:lwa\nfunc leftOne"), "unknown directive //lawful:lwa"},
		{"spaced directive", edit("//lawful:law\nfunc leftOne", "// lawful:law\nfunc leftOne"), "remove the space"},
		{"law on concrete type", edit("leftOne(g Group", "leftOne(g T"), "needs a parameter whose type is the interface"},
		{"law calls a function", edit("g.Mul(g.One(), a) == a", "f(a)") + "func f(int64) bool { return true }\n", "function calls are not supported"},
		{"law is a keyword", edit("func leftOne", "func theorem"), "law name theorem clashes"},
		{"law named as method", edit("func leftOne", "func Mul"), "same name as a method"},
		{"bad proof name", edit("//lawful:proof", "//lawful:proof Init"), "bad proof name"},
		{"duplicate proof name", groupSource + addMethod + "//lawful:proof\nvar _ Group = T{}\n", "Proofs.T is already used"},
		{"type error", method("return true"), "cannot use true"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			targets, err := Load(project(t, map[string]string{"p.go": tt.source}), "./...")
			if err == nil {
				t.Fatalf("no error; got %d targets", len(targets))
			}
			if !strings.Contains(err.Error(), tt.want) {
				t.Errorf("got %q, want %q", err, tt.want)
			}
		})
	}
	t.Run("test file", func(t *testing.T) {
		dir := project(t, map[string]string{"p.go": groupSource + addMethod, "p_test.go": "package p\n\n//lawful:law\nfunc f() {}\n"})
		if _, err := Load(dir, "./..."); err == nil || !strings.Contains(err.Error(), "not supported in _test.go") {
			t.Errorf("got %v", err)
		}
	})
}

// TestSemantics runs each method in Go and as generated Lean, and compares.
func TestSemantics(t *testing.T) {
	needLean(t)
	targets, err := Load("", "./testdata/ops")
	if err != nil {
		t.Fatal(err)
	}
	target := targets[0]
	ints := []int64{0, 1, -1, 2, -7, 1 << 32, 3037000500, math.MaxInt64, math.MaxInt64 - 1, math.MinInt64, math.MinInt64 + 1}
	var program strings.Builder
	program.WriteString(target.Generate())
	const chunk = 50 // Lean is slow to elaborate one long do block
	var want, labels []string
	for _, m := range target.Methods {
		fn := reflect.ValueOf(ops.Ops{}).MethodByName(m.Name)
		for i, a := range ints {
			for j, b := range ints {
				args, lean := []reflect.Value{}, ""
				numbers := 0
				for k, p := range m.Params {
					if p.Type == Bool {
						v := (i+j)>>(k%2)&1 == 1
						args, lean = append(args, reflect.ValueOf(v)), lean+fmt.Sprintf(" %t", v)
						continue
					}
					v := []int64{a, b}[numbers%2]
					numbers++
					args, lean = append(args, reflect.ValueOf(v)), lean+fmt.Sprintf(" (%d)", v)
				}
				if len(want)%chunk == 0 {
					fmt.Fprintf(&program, "def part%d : IO Unit := do\n", len(want))
				}
				fmt.Fprintf(&program, "  IO.println (toString (Proofs.Ops.%s%s))\n", m.Name, lean)
				want = append(want, fmt.Sprint(fn.Call(args)[0].Interface()))
				labels = append(labels, m.Name+lean)
			}
		}
	}
	program.WriteString("def main : IO Unit := do\n")
	for i := 0; i < len(want); i += chunk {
		fmt.Fprintf(&program, "  part%d\n", i)
	}
	file := filepath.Join(t.TempDir(), "Main.lean")
	if err := os.WriteFile(file, []byte(program.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command("lean", "--run", file).Output()
	if err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	got := strings.Fields(string(out))
	if len(got) != len(want) || len(target.Methods) != reflect.TypeFor[ops.Interface]().NumMethod() {
		t.Fatalf("got %d values from %d methods, want %d:\n%.1500s", len(got), len(target.Methods), len(want), out)
	}
	for i := range want {
		if got[i] != want[i] {
			t.Errorf("%s: Lean gives %s, Go gives %s", labels[i], got[i], want[i])
		}
	}
}
