# lawful

[日本語](README.ja.md)

lawful attaches algebraic laws, such as associativity, units and inverses, to Go interfaces and functions, and checks with [Lean 4](https://lean-lang.org) proofs that they hold.

## Usage

Write each law as an ordinary Go function and mark it `//lawful:law`. Then use the interface as a type constraint. lawful proves the laws for every type that you pass.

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

func Sum[Op Group[G], G any](xs []G) G {
	var op Op
	total := op.One()
	for _, x := range xs {
		total = op.Mul(total, x)
	}
	return total
}

type IntAdd struct{}

func (IntAdd) Mul(a, b int64) int64 { return a + b }
func (IntAdd) One() int64           { return 0 }
func (IntAdd) Inv(a int64) int64    { return -a }

var total = Sum[IntAdd]([]int64{1, 2, 3}) // IntAdd must be a group
```

As usual in Go, `IntAdd` does not have to say which interfaces it satisfies.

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

If you change `Mul` to subtraction, the check points to the use, names the law that fails, in red on a terminal, shows a counterexample and exits with status 1. Set `NO_COLOR` to turn the color off.

```console
$ lawful check ./...
group.go:32:13: IntAdd: Group.assoc is not proved
	law at group.go:13:1: does not hold: counterexample a = 0, b = 0, c = 1
```

See [examples/group](examples/group) for the full example.

## Where laws are checked

- **Type arguments**: functions and types work alike, as in `Sum[IntAdd](xs)` and `var t SegTree[And, bool]`. Inferred type arguments count too. In generic code, the constraint of a type parameter must include the laws that the code relies on.
- **Declarations**: `var _ Group[int64] = IntAdd{}` at package level checks a type before anything uses it, which is useful in a library.

Each type is proved once, however many uses it has. If a law fails, every place that needs it is listed. This also covers types from other modules, so a change there can make your check fail.

For stronger laws, embed the interface in a new one.

```go
type AbelianGroup[G any] interface{ Group[G] }

//lawful:law
func comm[G comparable](g AbelianGroup[G], a, b G) bool { return g.Mul(a, b) == g.Mul(b, a) }
```

The Go compiler cannot tell `AbelianGroup` from `Group`, because their methods are the same, but lawful does. A function that requires `AbelianGroup` checks the laws of `Group` too.

An interface with laws cannot be the type of a variable, parameter or field, because such a value could be of a type that breaks them. The only exceptions are the interface parameter of a law and a declaration such as `var _ Group[int64] = IntAdd{}`.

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
2. Write the proofs for the type `IntAdd` in `lean/Proofs/IntAdd.lean`. `lawful gen` never touches this file, and `lawful check` finds it by its name.

```lean
import LawfulGen.Proofs.IntAdd
namespace Proofs.IntAdd

theorem assoc : Law.assoc := by
  intro a b c
  simp only [Mul]
  grind
```

If there is a theorem with the same name as the law, it is checked instead of trying an automatic proof.

Only the laws that the checked packages need are defined, so a proof of another law does not compile. If you write proofs by hand, declare the interfaces next to the type, as in `var _ Group[int64] = IntAdd{}`. These laws are then always defined.

For a type from another module, put the proofs in your own module. If you have none, those in the module of the type are used.

If two types have the same name, name the proofs of one of them on its declaration. They then go in `lean/Proofs/OtherAdd.lean`.

```go
//lawful:proof Proofs.OtherAdd
var _ Group[int64] = other.IntAdd{}
```

## Rules

- The law of an interface must be in the same package as the interface. Laws of embedded interfaces are checked too.
- On a `var _`, `//lawful:proof` is optional and only sets the name of the proofs. On a function it is required. The default name is `Proofs.TypeName`, or for a function `add`, `Proofs.Add`.
- Only non-generic named types can be proved, not pointers to them. Their methods must be their own, not promoted from an embedded field.
- A claim for functions must pass its own parameters to the law, each once. The functions must be package-level and not generic.
- Uses are checked in the packages that you name, not in their dependencies or in `_test.go` files. If a use relies on a declaration in a dependency, `lawful check` checks that declaration too.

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
