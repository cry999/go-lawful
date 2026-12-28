# lawful

[日本語](README.ja.md)

lawful attaches algebraic laws, such as associativity, units and inverses, to Go interfaces, and checks with [Lean 4](https://lean-lang.org) proofs that the types implementing them satisfy those laws.

## Usage

Write each law as an ordinary Go function and mark it `//lawful:law`. Mark the declaration of an implementing type `//lawful:proof`.

```go
type Group[G any] interface {
	Mul(a, b G) G
	One() G
	Inv(a G) G
}

//lawful:law
func assoc[G comparable](g Group[G], a, b, c G) bool {
	return g.Mul(g.Mul(a, b), c) == g.Mul(a, g.Mul(b, c))
}

type IntAdd struct{}

//lawful:proof Proofs.IntAdd
var _ Group[int64] = IntAdd{}

func (IntAdd) Mul(a, b int64) int64 { return a + b }
```

Run it with `lean` (tested with v4.33.0) on your PATH.

```console
$ go install github.com/cry999/go-lawful/cmd/lawful@latest
$ lawful check ./...
ok    IntAdd assoc (automatic)
```

If you change `Mul` to subtraction, the check shows a counterexample and exits with status 1.

```console
$ lawful check ./...
FAIL  IntAdd assoc

1 of 1 laws are not proved:
group.go:31:5: IntAdd assoc (law at group.go:13:1): does not hold: counterexample a = 0, b = 0, c = 1
```

See [examples/group](examples/group) for the full example.

## Handwritten proofs

Lean first tries to prove each law automatically. Laws that it cannot prove need a handwritten proof.

1. Run `lawful gen ./...` to write the definitions and a Lake project to `lean/` in the root of the Go module.
2. Write the proof for `//lawful:proof Proofs.IntAdd` in `lean/Proofs/IntAdd.lean`. `lawful gen` never touches this file.

```lean
import LawfulGen.Proofs.IntAdd
namespace Proofs.IntAdd

theorem assoc : Law.assoc := by
  intro a b c
  simp only [Mul]
  grind
```

If there is a theorem with the same name as the law, it is checked instead of trying an automatic proof.

## Rules

- A law must be in the same package as its interface. Laws of embedded interfaces are checked too.
- If you leave out the name after `//lawful:proof`, the proof is called `Proofs.TypeName`.
- Implementations without `//lawful:proof` are not checked.

## Supported Go

| | Supported |
|---|---|
| Types | `int64`, `bool` |
| Expressions | constants, parameters, `+ - *`, comparisons, `&& \|\| !` |
| Statements | `if`, `return` |

Anything else is an error, including loops, assignments, division, function calls, pointers, `int` and `float64`. `int64` maps to Lean's `Int64`, so overflow wraps around as it does in Go.

## What you have to trust

- The translation from Go (`load.go`, `translate.go` and `lean.go`), the Lean kernel and the Go compiler.
- Every check generates the definitions afresh, so a stale `lean/LawfulGen` does not change the result.
- Proofs that use `sorry`, or any axiom other than `propext`, `Classical.choice` and `Quot.sound`, are refused. This includes proofs by `bv_decide` and `native_decide`.
- Compiling a proof file can run arbitrary code. Do not check proof files that you do not trust.
