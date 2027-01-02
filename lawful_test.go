package lawful

import (
	"context"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"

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
	files["go.mod"] = "module p\n\ngo 1.27\n"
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

// TestLeanTimeout checks that a slow Lean, which may be elan downloading the
// real one, is not reported as a bug in lawful.
func TestLeanTimeout(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("needs a shell script as lean")
	}
	targets, err := Load(project(t, map[string]string{"p.go": groupSource + addMethod}), "./...")
	if err != nil {
		t.Fatal(err)
	}
	defer func(d time.Duration) { leanTimeout = d }(leanTimeout)
	leanTimeout = time.Second
	for _, tt := range []struct{ name, script, want string }{
		{"download", "echo info: downloading >&2\nexec sleep 30", "Lean is not ready: lean timed out after 1s\nelan may still be downloading it; run `lean --version` until it prints a version, then try again\ninfo: downloading"},
		{"compile", "[ \"$1\" = --version ] || exec sleep 30", "p.go:17:5: compiling the generated Lean: lean timed out after 1s"},
		{"broken", "echo no default toolchain >&2\nexit 1", "cannot run Lean: exit status 1\nno default toolchain"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			bin := t.TempDir()
			if err := os.WriteFile(filepath.Join(bin, "lean"), []byte("#!/bin/sh\n"+tt.script+"\n"), 0o755); err != nil {
				t.Fatal(err)
			}
			t.Setenv("PATH", bin+string(os.PathListSeparator)+os.Getenv("PATH"))
			if _, err := Check(context.Background(), targets); err == nil || !strings.Contains(err.Error(), tt.want) {
				t.Errorf("got %v, want %q", err, tt.want)
			}
		})
	}
}

const useSource = `package p

type Group[G any] interface{ Mul(a, b G) G }

//lawful:law
func assoc[G comparable](g Group[G], a, b, c G) bool { return g.Mul(g.Mul(a, b), c) == g.Mul(a, g.Mul(b, c)) }

type Abelian[G any] interface{ Group[G] }

//lawful:law
func comm[G comparable](g Abelian[G], a, b G) bool { return g.Mul(a, b) == g.Mul(b, a) }

type Add struct{}

//lawful:proof
var _ Abelian[int64] = Add{}

func (Add) Mul(a, b int64) int64 { return a + b }

type Plain struct{}

//lawful:proof
var _ Group[int64] = Plain{}

func (Plain) Mul(a, b int64) int64 { return a + b }

type Sub struct{}

func (Sub) Mul(a, b int64) int64 { return a - b }

func Sum[Op Group[G], G any](xs ...G) (r G) {
	var op Op
	for _, x := range xs {
		r = op.Mul(r, x)
	}
	return r
}

func SumAny[Op Abelian[G], G any](xs ...G) (r G) { return r }

type Folder[Op Group[G], G any] struct{ total G }

func (f *Folder[Op, G]) Add(x G) { f.total = Sum[Op](f.total, x) }

`

// TestUses checks the places that rely on laws. A want is part of the only
// error, or if it starts with @, a law that must be proved and the positions in
// p.go that need it. The empty want means that only the declared claims are
// checked, without an error.
func TestUses(t *testing.T) {
	for _, tt := range []struct{ name, source, want string }{
		{"proved", "var _ = Sum[Add](int64(1))", ""},
		{"no proof", "var _ = Sum[Sub](int64(1))", "@Sub Group.assoc 45:9"},
		{"function value", "var _ func(...int64) int64 = Sum[Sub]", "@Sub Group.assoc 45:30"},
		{"inferred", "func f[Op Group[int64]](Op) {}\nfunc g() { f(Sub{}) }", "@Sub Group.assoc 46:12"},
		{"alias", "type S = Sub\nvar _ = Sum[S](int64(1))", "@Sub Group.assoc 46:9"},
		{"pointer", "var _ = Sum[*Add](int64(1))", "*Add satisfies"},
		{"promoted", "type E struct{ Add }\nvar _ = Sum[E](int64(1))", "E.Mul must be declared directly on E, not promoted from an embedded field (E needs laws at "},
		{"interface", "type I interface{ Mul(a, b int64) int64 }\nvar _ = Sum[I](int64(1))", "I satisfies"},
		{"generic type", "var _ Folder[Sub, int64]", "@Sub Group.assoc 45:7"},
		{"generic type proved", "var _ Folder[Plain, int64]", ""},
		{"generic alias", "type A[Op Group[int64]] = []Op\nvar _ A[Sub]", "@Sub Group.assoc 46:7"},
		{"constraint alias", "type C[G any] = Group[G]\nfunc f[Op C[int64]]() {}\nfunc g() { f[Sub]() }", "@Sub Group.assoc 47:12"},
		{"constraint literal", "func f[Op interface{ interface{ Group[int64] }; comparable }]() {}\nfunc g() { f[Sub]() }", "@Sub Group.assoc 46:12"},
		{"generic method", "type M[G any] struct{}\nfunc (M[G]) F[Op Group[G]]() {}\nfunc g() { M[int64]{}.F[Sub]() }", "@Sub Group.assoc 47:23"},
		{"generic method proved", "type M[G any] struct{}\nfunc (M[G]) F[Op Group[G]]() {}\nfunc g() { M[int64]{}.F[Add]() }", ""},
		{"stronger is enough", "var _ = SumAny[Add](int64(1))", ""},
		{"weaker is not", "var _ = SumAny[Plain](int64(1))", "@Plain Abelian.comm 45:9"},
		{"pass on", "func f[Op Abelian[G], G any](x G) G { return Sum[Op](x) }", ""},
		{"pass on weaker", "func f[Op Group[G], G any](x G) G { return SumAny[Op](x) }", "SumAny needs the laws of Abelian[G], which the constraint of Op does not include"},
		{"separate proofs", "type Both interface{ Group[int64]; Neg }\ntype Neg interface{ Mul(a, b int64) int64 }\n//lawful:law\nfunc neg(n Neg, a int64) bool { return n.Mul(a, 0) == a }\n//lawful:proof Proofs.PlainNeg\nvar _ Neg = Plain{}\nfunc f[Op Both]() {}\nfunc g() { f[Plain]() }", ""},
		{"variable", "var v Group[int64]", "p.go:45:7: Group has laws, so it can only be used as a type constraint"},
		{"unmarked declaration", "var _ Group[int64] = Sub{}", "@Sub Group.assoc 45:5"},
		{"unmarked declaration in a group", "var (\n\t//lawful:proof Proofs.A\n\t_ Group[int64] = Add{}\n\t_ Group[int64] = Sub{}\n)", "@Sub Group.assoc 48:2"},
		{"pointer assertion", "var _ Group[int64] = &Sub{}", "not pointers"},
		{"proof of a pointer", "//lawful:proof\nvar _ Group[int64] = &Sub{}", "not pointers"},
		{"parameter", "func f(g Group[int64]) {}", "Group has laws"},
		{"field", "type S struct{ Group[int64] }", "Group has laws"},
		{"slice", "var v []Group[int64]", "Group has laws"},
		{"assertion", "func f(x any) { _ = x.(Group[int64]) }", "Group has laws"},
		{"type argument", "func f[T any]() {}\nfunc g() { f[Group[int64]]() }", "Group has laws"},
		{"embedding interface", "var v Abelian[int64]", "Abelian has laws"},
		{"literal", "var v interface{ Group[int64] }", "Group has laws"},
		{"value alias", "type A = Group[int64]\nvar v A", "A has laws"},
		{"value of a parameter", "func f[Op Group[int64]](op Op) {}", ""},
		{"used twice", "var _ = Sum[Sub](int64(1))\nvar _ = Sum[Sub](int64(2))", "@Sub Group.assoc 45:9 46:9"},
		{"declared and used", "var _ = Sum[Sub](int64(1))\nvar _ Group[int64] = Sub{}", "@Sub Group.assoc 46:5 45:9"},
		{"weaker, then stronger", "var _ = Sum[Sub](int64(1))\nvar _ = SumAny[Sub](int64(1))", "@Sub Group.assoc 45:9 46:9"},
		{"unexported", "type sub struct{ }\nfunc (sub) Mul(a, b int64) int64 { return a - b }\nvar _ = Sum[sub](int64(1))", "@sub Group.assoc 47:9"},
		{"unsupported method", "type Div struct{ }\nfunc (Div) Mul(a, b int64) int64 { return a / b }\nvar _ = Sum[Div](int64(1))", "Div.Mul: operator / is not supported (Div needs laws at "},
		{"declaration without laws", "type I interface{ Mul(a, b int64) int64 }\nvar _ I = Sub{}\nvar _ I = &Sub{}", ""},
		{"interface value", "func f[Op Group[int64]](op Op) { var _ Group[int64] = op }", "Group has laws"},
		{"declared interface value", "var x interface{ Mul(a, b int64) int64 }\nvar _ Group[int64] = x", "only non-generic named types"},
		{"defined type", "type D Group[int64]", "D would lose the laws of Group[int64]"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			targets, err := Load(project(t, map[string]string{"p.go": useSource + tt.source + "\n"}), "./...")
			law, isLaw := strings.CutPrefix(tt.want, "@")
			if tt.want != "" && !isLaw {
				if err == nil || !strings.Contains(err.Error(), tt.want) || strings.Contains(err.Error(), "\n") {
					t.Errorf("got %v, want one error with %q", err, tt.want)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			var got []string
			for _, target := range targets {
				for _, l := range target.Laws {
					s := target.Impl + " " + l.Structure + "." + l.Name
					for _, pos := range l.Needed {
						s += fmt.Sprintf(" %d:%d", pos.Line, pos.Column)
					}
					got = append(got, s)
				}
			}
			if isLaw && !slices.Contains(got, law) {
				t.Errorf("got laws %q, want %q", got, law)
			}
			if !isLaw && slices.ContainsFunc(targets, func(t *Target) bool { return t.Impl != "Add" && t.Impl != "Plain" }) {
				t.Errorf("got laws %q, want only those of Add and Plain", got)
			}
		})
	}
}

// TestProveUses checks laws that only a use claims, from Go source to Lean.
func TestProveUses(t *testing.T) {
	const source = useSource + "var _ = Sum[Sub](int64(1))\n"
	good := strings.ReplaceAll(source, "return a - b", "return b + a")
	const proof = "import LawfulGen.Proofs.Sub\nnamespace Proofs.Sub\ntheorem assoc : Law.assoc := by\n  intro a b c\n  simp only [Mul]\n  grind\n"
	const commProof = proof + "theorem comm : Law.comm := by\n  intro a b\n  simp only [Mul]\n  grind\n"
	// A module of its own for the type, with a proof or without.
	dep := func(files map[string]string) map[string]string {
		files["p.go"] = "package p\n\nimport (\n\t\"dep/alg\"\n\t\"dep/impl\"\n)\n\nvar _ = alg.Sum[impl.Sub](int64(1))\n"
		files["dep/go.mod"] = "module dep\n\ngo 1.27\n"
		files["dep/alg/alg.go"] = strings.Replace(useSource, "package p", "package alg", 1)
		files["dep/impl/impl.go"] = "package impl\n\ntype Sub struct{}\n\nfunc (Sub) Mul(a, b int64) int64 { return b + a }\n"
		return files
	}
	for _, tt := range []struct {
		name   string
		files  map[string]string
		status Status
		detail string
	}{
		{"holds", map[string]string{"p.go": good}, Auto, ""},
		{"does not hold", map[string]string{"p.go": source}, Failed, "counterexample a = 0, b = 0, c = 1"},
		{"handwritten", map[string]string{"p.go": good, "lean/Proofs/Sub.lean": proof}, Manual, ""},
		{"handwritten for more laws", map[string]string{"p.go": good, "lean/Proofs/Sub.lean": commProof}, Failed, "var _ Interface = Sub{}"},
		{"handwritten for more laws, declared", map[string]string{"p.go": good + "var _ Abelian[int64] = Sub{}\n", "lean/Proofs/Sub.lean": commProof}, Manual, ""},
		{"other module", dep(map[string]string{}), Auto, ""},
		{"other module, own proof", dep(map[string]string{"lean/Proofs/Sub.lean": proof, "dep/lean/Proofs/Sub.lean": "broken"}), Manual, ""},
		{"other module, its proof", dep(map[string]string{"dep/lean/Proofs/Sub.lean": proof}), Manual, ""},
	} {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			needLean(t)
			dir := project(t, tt.files)
			if tt.files["dep/go.mod"] != "" {
				const mod = "module p\n\ngo 1.27\n\nrequire dep v0.0.0\n\nreplace dep => ./dep\n"
				if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(mod), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			targets, err := Load(dir, ".")
			if err != nil {
				t.Fatal(err)
			}
			targets = slices.DeleteFunc(targets, func(t *Target) bool { return t.Impl != "Sub" })
			results, err := Check(context.Background(), targets)
			if err != nil {
				t.Fatal(err)
			}
			if len(results) == 0 {
				t.Fatal("no results")
			}
			for _, r := range results {
				if r.Law.Name == "assoc" && (r.Status != tt.status || !strings.Contains(r.Detail, tt.detail)) {
					t.Errorf("got status %d (%s), want %d (%s)", r.Status, r.Detail, tt.status, tt.detail)
				}
			}
		})
	}
}

// TestDeclaredNextToType checks that what the author of a type declares is
// defined, so that handwritten proofs of it compile, wherever it is used.
func TestDeclaredNextToType(t *testing.T) {
	dir := project(t, map[string]string{
		"p.go":   strings.Replace(useSource, "type Plain struct{}", "type Neg interface{ Mul(a, b int64) int64 }\n\n//lawful:law\nfunc neg(n Neg, a int64) bool { return n.Mul(a, 0) == a }\n\nvar _ Neg = Sub{}\n\ntype Plain struct{}", 1),
		"q/q.go": "package q\n\nimport \"p\"\n\nvar _ = p.Sum[p.Sub](int64(1))\n",
	})
	targets, err := Load(dir, "./q")
	if err != nil {
		t.Fatal(err)
	}
	if len(targets) != 1 || len(targets[0].Laws) != 2 {
		t.Errorf("got %+v, want one target with assoc and neg", targets)
	}
}

// TestUseOfOtherPackage checks that a proof outside the packages to check is
// loaded if, and only if, they rely on it, and is not written by WriteFiles.
func TestUseOfOtherPackage(t *testing.T) {
	dir := project(t, map[string]string{
		"p.go":   useSource,
		"q/q.go": "package q\n\nimport \"p\"\n\nvar _ = p.Sum[p.Add](int64(1))\n",
		"r/r.go": "package r\n\nimport \"p\"\n\nvar _ = p.Sum[p.Sub](int64(1))\n",
	})
	targets, err := Load(dir, "./q")
	if err != nil {
		t.Fatal(err)
	}
	if len(targets) != 1 || targets[0].Impl != "Add" || !targets[0].Dep {
		t.Errorf("got %+v, want only Add as a dependency", targets)
	}
	if files, err := WriteFiles(targets); len(files) > 0 || err != nil {
		t.Errorf("wrote %v, %v", files, err)
	}
	targets, err = Load(dir, "./r")
	if err != nil {
		t.Fatal(err)
	}
	if len(targets) != 1 || targets[0].Impl != "Sub" || targets[0].Dep || filepath.Base(targets[0].Pos.Filename) != "r.go" {
		t.Errorf("got %+v, want only Sub, at its use in r.go", targets)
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
		{"duplicate proof name", groupSource + addMethod + "//lawful:proof Proofs.T\nvar _ Group = U{}\ntype U struct{}\nfunc (U) One() int64 { return 0 }\nfunc (U) Mul(a, b int64) int64 { return a + b }\n", "Proofs.T is already used"},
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
