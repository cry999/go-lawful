# lawful

[English](README.md)

Goのinterfaceや関数に代数法則（結合律、単位元、逆元など）を付け、それが成り立つことを[Lean 4](https://lean-lang.org)の証明で確かめるツールです。

## 使い方

法則は普通のGo関数として書き、`//lawful:law`を付けます。そのinterfaceを型制約として使うと、渡した型ごとに、lawfulが法則を証明します。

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

var total = Sum[IntAdd]([]int64{1, 2, 3}) // IntAddは群でなければならない
```

Goの普通のinterfaceと同じく、`IntAdd`の側で、どのinterfaceを満たすかを宣言する必要はありません。

`lean`（v4.33.0で確認）をPATHに置いて実行します。[elan](https://github.com/leanprover/elan)を使う場合は、先にLean本体をダウンロードしておきます。そうしないと、最初の`lawful check`の中でダウンロードが始まり、時間切れになることがあります。

```console
$ elan toolchain install leanprover/lean4:v4.33.0
$ elan default leanprover/lean4:v4.33.0
```

```console
$ go install github.com/cry999/go-lawful/cmd/lawful@latest
$ lawful check ./...
IntAdd satisfies Group
```

型ごとに、法則をすべて満たすinterfaceを、埋め込まれたものも含めて並べます。関数の場合は、満たす法則を並べます。

`Mul`を引き算に変えると、使った行、満たさない法則、反例を示して終了コード1で失敗します。端末では法則の行が赤字になります。色を消すには`NO_COLOR`を設定します。

```console
$ lawful check ./...
group.go:32:13: IntAdd: Group.assoc is not proved
	law at group.go:13:1: does not hold: counterexample a = 0, b = 0, c = 1
```

全体の例は[examples/group](examples/group)にあります。

## 法則を検査する場所

- **型引数**: `Sum[IntAdd](xs)`のような関数も、`var t SegTree[And, bool]`のような型も対象です。推論された型引数も検査します。ジェネリックなコードの中では、頼っている法則が型引数の制約に含まれている必要があります。
- **宣言**: パッケージ直下に`var _ Group[int64] = IntAdd{}`と書くと、まだ使う場所がなくても検査します。ライブラリの作者が先に確かめるときに使います。

同じ型は、何か所で使っても1回だけ証明します。法則が成り立たなければ、それを必要とする場所をすべて示します。ほかのモジュールの型も対象なので、そちらの変更で自分の検査が失敗することもあります。

より強い法則は、interfaceを埋め込んだ別のinterfaceに付けます。

```go
type AbelianGroup[G any] interface{ Group[G] }

//lawful:law
func comm[G comparable](g AbelianGroup[G], a, b G) bool { return g.Mul(a, b) == g.Mul(b, a) }
```

`AbelianGroup`と`Group`はメソッドが同じなので、Goコンパイラは区別できませんが、lawfulは区別します。`AbelianGroup`を求める関数では、`Group`の法則も検査します。

法則を持つinterfaceは、変数、引数、フィールドの型には使えません。法則を満たさない型の値が入りうるためです。例外は、法則の関数が受け取るinterfaceの引数と、`var _ Group[int64] = IntAdd{}`のような宣言だけです。

## 関数に法則を直接主張する

受け入れる型がなく、`add`のような関数だけがある場合は、関数に法則を直接主張できます。この法則は、interfaceの代わりに関数を受け取ります。

```go
//lawful:law
func Assoc[G comparable](mul func(G, G) G, a, b, c G) bool {
	return mul(mul(a, b), c) == mul(a, mul(b, c))
}

func add(a, b int64) int64 { return a + b }

//lawful:proof Proofs.Add
func _(a, b, c int64) bool { return Assoc(add, a, b, c) }
```

「すべての`a`、`b`、`c`について、`add`は`Assoc`を満たす」と読みます。普通のGoコードなので、型はコンパイラが検査します。また、特定の法則を名指しするので、別のパッケージにある同名の法則とすり替わることはありません。

- 複数の法則は`&&`でつなぎます。例: `return Assoc(add, a, b, c) && Comm(add, a, b)`
- 法則は複数の関数を受け取れます。たとえば`f`が準同型であることは`Hom(f, mulG, mulH, a, b)`のように書けます。
- interfaceの法則からも使えます。例: `return Assoc(g.Mul, a, b, c)`

全体の例は[examples/function](examples/function)にあります。

## 手書きの証明

まずLeanが自動で証明を試みます。解けない法則は手で証明します。

1. `lawful gen ./...`を実行すると、Goモジュール直下の`lean/`に定義とLakeプロジェクトができます。
2. 型`IntAdd`の証明は`lean/Proofs/IntAdd.lean`に書きます。`lawful gen`はこのファイルに触りません。`lawful check`はファイル名から証明を見つけます。

```lean
import LawfulGen.Proofs.IntAdd
namespace Proofs.IntAdd

theorem assoc : Law.assoc := by
  intro a b c
  simp only [Mul]
  grind
```

法則と同じ名前の定理があれば、自動証明の代わりにそれを検査します。

定義されるのは、検査するパッケージが必要とする法則だけです。それ以外の法則の証明があると、コンパイルに失敗します。手で証明を書く場合は、型のそばに`var _ Group[int64] = IntAdd{}`のように宣言してください。宣言した法則は常に定義されます。

ほかのモジュールの型の証明は、自分のモジュールに置きます。なければ、その型のモジュールにある証明を使います。

同じ名前の型が2つある場合は、片方の宣言で証明に名前を付けます。この例の証明は`lean/Proofs/OtherAdd.lean`に書きます。

```go
//lawful:proof Proofs.OtherAdd
var _ Group[int64] = other.IntAdd{}
```

## 規則

- interfaceの法則は、そのinterfaceと同じパッケージに置きます。埋め込んだinterfaceの法則も検査します。
- `var _`に付ける`//lawful:proof`は任意で、証明の名前を決めるためだけに使います。関数への主張では必須です。名前を省略すると`Proofs.型名`、関数`add`なら`Proofs.Add`になります。
- 証明できるのは、ジェネリックでない名前付きの型だけです。ポインタは対象外です。メソッドは、埋め込んだフィールドのものではなく、その型自身のものに限ります。
- 関数への主張では、自分の引数を1回ずつ法則に渡します。対象はパッケージ直下の、ジェネリックでない関数だけです。
- 使用箇所を検査するのは、指定したパッケージだけです。依存先のパッケージと`_test.go`は対象外です。依存先にある宣言に頼っている場合は、`lawful check`がその宣言も検査します。

## 対応範囲

| | 対応 |
|---|---|
| 型 | `int64`、`bool` |
| 式 | 定数、引数、`+ - *`、比較、`&& \|\| !` |
| 文 | `if`、`return` |

それ以外（ループ、代入、割り算、法則の外での関数呼び出し、ポインタ、`int`、`float64`など）はエラーになります。`int64`はLeanの`Int64`に対応し、オーバーフローはGoと同じく折り返します。

## 何を信頼しているか

- Goからの変換（`load.go`、`claim.go`、`use.go`、`translate.go`、`lean.go`）、Leanのカーネル、Goコンパイラを信頼します。
- 検査のたびに定義を作り直すので、`lean/LawfulGen`が古くても結果は変わりません。
- `sorry`と、`propext`、`Classical.choice`、`Quot.sound`以外の公理に頼る証明は拒否します。`bv_decide`や`native_decide`の証明も対象です。
- 証明ファイルのコンパイル中は任意のコードが動きます。信頼できない証明ファイルは検査しないでください。
