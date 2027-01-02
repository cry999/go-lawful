# lawful

[English](README.md)

Goのinterfaceや関数に代数法則（結合律、単位元、逆元など）を付け、それが成り立つことを[Lean 4](https://lean-lang.org)の証明で確かめるツールです。

## 使い方

法則は普通のGo関数として書き、`//lawful:law`を付けます。実装する型の宣言には`//lawful:proof`を付けます。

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

`Mul`を引き算に変えると、満たさない法則と反例を示して終了コード1で失敗します。端末では法則の行が赤字になります。色を消すには`NO_COLOR`を設定します。

```console
$ lawful check ./...
group.go:31:5: IntAdd: Group.assoc is not proved
	law at group.go:13:1: does not hold: counterexample a = 0, b = 0, c = 1
```

全体の例は[examples/group](examples/group)にあります。

## 法則を満たす型だけを受け入れる

interfaceを型制約として使うと、「法則を満たす型だけを受け入れる」という宣言になります。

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

証明のない型を渡すと、使った行でエラーになります。たとえば`Sum[IntSub](xs)`の場合です。

```console
$ lawful check ./...
/path/to/main.go:12:9: Sum needs a proof that IntSub satisfies the laws of Group[int64]; declare it with //lawful:proof
```

より強い法則は、interfaceを埋め込んだ別のinterfaceに付けます。

```go
type AbelianGroup[G any] interface{ Group[G] }

//lawful:law
func comm[G comparable](g AbelianGroup[G], a, b G) bool { return g.Mul(a, b) == g.Mul(b, a) }
```

`AbelianGroup`と`Group`はメソッドが同じなので、Goコンパイラは区別できませんが、lawfulは区別します。`AbelianGroup`の証明は`Group`の証明としても通用しますが、逆は通用しません。

法則を持つinterfaceは、変数、引数、フィールドの型には使えません。証明のない型の値が入りうるためです。例外は、法則の関数が受け取るinterfaceの引数と、`//lawful:proof`を付けた`var _`だけです。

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
2. `//lawful:proof Proofs.IntAdd`の証明は`lean/Proofs/IntAdd.lean`に書きます。`lawful gen`はこのファイルに触りません。

```lean
import LawfulGen.Proofs.IntAdd
namespace Proofs.IntAdd

theorem assoc : Law.assoc := by
  intro a b c
  simp only [Mul]
  grind
```

法則と同じ名前の定理があれば、自動証明の代わりにそれを検査します。

## 規則

- interfaceの法則は、そのinterfaceと同じパッケージに置きます。埋め込んだinterfaceの法則も検査します。
- `//lawful:proof`の後の名前を省略すると、証明の名前は`Proofs.型名`、関数`add`なら`Proofs.Add`です。
- 関数への主張では、自分の引数を1回ずつ法則に渡します。対象はパッケージ直下の、ジェネリックでない関数だけです。
- `//lawful:proof`を付けていない実装は、法則を求める型引数として使った箇所でだけエラーになります。
- 使用箇所を検査するのは、指定したパッケージだけです。依存先のパッケージと`_test.go`は対象外です。依存先にある証明に頼っている場合は、`lawful check`がその証明も検査します。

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
