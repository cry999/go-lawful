# lawful

[日本語](README.ja.md)

lawful attaches algebraic laws, such as associativity, units and inverses, to Go interfaces and functions, and checks with [Lean 4](https://lean-lang.org) proofs that they hold.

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

Run it with `lean` (tested with v4.33.0) on your PATH. If you use [elan](https://github.com/leanprover/elan), download Lean first. Otherwise the first `lawful check` starts the download and can time out.

```console
$ elan toolchain install leanprover/lean4:v4.33.0
$ elan default leanprover/lean4:v4.33.0
```

```console
$ go install github.com/cry999/go-lawful/cmd/lawful@latest
$ lawful check ./...
IntAdd satisfies Group
```

Each type is listed with the interfaces whose laws it satisfies, including embedded ones. For a function, the laws are listed instead.

If you change `Mul` to subtraction, the check names the law that fails, in red on a terminal, shows a counterexample and exits with status 1. Set `NO_COLOR` to turn the color off.

```console
$ lawful check ./...
group.go:31:5: IntAdd: Group.assoc is not proved
	law at group.go:13:1: does not hold: counterexample a = 0, b = 0, c = 1
```

See [examples/group](examples/group) for the full example.

## Requiring laws

To accept only types that satisfy the laws, use the interface as a type constraint.

```go
func Sum[Op Group[G], G any](xs []G) G {
	var op Op
	total := op.One()
	for _, x := range xs {
		total = op.Mul(total, x)
	}
	return total
}

var total = Sum[IntAdd]([]int64{1, 2, 3})
```

A type argument without a proof is an error where it is used. For example, for `Sum[IntSub](xs)`:

```console
$ lawful check ./...
/path/to/main.go:12:9: Sum needs a proof that IntSub satisfies the laws of Group[int64]; declare it with //lawful:proof
```

For stronger laws, embed the interface in a new one.

```go
type AbelianGroup[G any] interface{ Group[G] }

//lawful:law
func comm[G comparable](g AbelianGroup[G], a, b G) bool { return g.Mul(a, b) == g.Mul(b, a) }
```

The Go compiler cannot tell `AbelianGroup` from `Group`, because their methods are the same, but lawful does. A proof of `AbelianGroup` also counts as one of `Group`, but not the other way round.

An interface with laws cannot be the type of a variable, parameter or field, because such a value could be of a type without a proof. The only exceptions are the interface parameter of a law and the `var _` of a `//lawful:proof`.

## Laws of a single function

If there is no type to accept, only a function such as `add`, claim a law for the function directly. Such a law takes functions instead of an interface.

```go
//lawful:law
func Assoc[G comparable](mul func(G, G) G, a, b, c G) bool {
	return mul(mul(a, b), c) == mul(a, mul(b, c))
}

func add(a, b int64) int64 { return a + b }

//lawful:proof Proofs.Add
func _(a, b, c int64) bool { return Assoc(add, a, b, c) }
```

The claim reads "for all `a`, `b` and `c`, `Assoc` holds for `add`". It is ordinary Go, so the compiler checks its types, and it names one particular law, so a law of the same name in another package cannot replace it.

- Join several laws with `&&`: `return Assoc(add, a, b, c) && Comm(add, a, b)`.
- A law can take several functions, for example to say that `f` is a homomorphism: `Hom(f, mulG, mulH, a, b)`.
- The law of an interface can use it too: `return Assoc(g.Mul, a, b, c)`.

See [examples/function](examples/function) for the full example.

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

- The law of an interface must be in the same package as the interface. Laws of embedded interfaces are checked too.
- If you leave out the name after `//lawful:proof`, the proof is called `Proofs.TypeName`, or for a function `add`, `Proofs.Add`.
- A claim for functions must pass its own parameters to the law, each once. The functions must be package-level and not generic.
- An implementation without `//lawful:proof` is an error only where it is used as a type argument that needs the laws.
- Uses are checked in the packages that you name, not in their dependencies or in `_test.go` files. If a use relies on a proof in a dependency, `lawful check` checks that proof too.

## Supported Go

| | Supported |
|---|---|
| Types | `int64`, `bool` |
| Expressions | constants, parameters, `+ - *`, comparisons, `&& \|\| !` |
| Statements | `if`, `return` |

Anything else is an error, including loops, assignments, division, function calls (except in laws), pointers, `int` and `float64`. `int64` maps to Lean's `Int64`, so overflow wraps around as it does in Go.

## What you have to trust

- The translation from Go (`load.go`, `claim.go`, `use.go`, `translate.go` and `lean.go`), the Lean kernel and the Go compiler.
- Every check generates the definitions afresh, so a stale `lean/LawfulGen` does not change the result.
- Proofs that use `sorry`, or any axiom other than `propext`, `Classical.choice` and `Quot.sound`, are refused. This includes proofs by `bv_decide` and `native_decide`.
- Compiling a proof file can run arbitrary code. Do not check proof files that you do not trust.
