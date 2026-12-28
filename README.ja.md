# lawful

[English](README.md)

Goのinterfaceに代数法則（結合律、単位元、逆元など）を付け、実装した型がその法則を満たすことを[Lean 4](https://lean-lang.org)の証明で確かめるツールです。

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

`lean`（v4.33.0で確認）をPATHに置いて実行します。

```console
$ go install github.com/cry999/go-lawful/cmd/lawful@latest
$ lawful check ./...
ok    IntAdd assoc (automatic)
```

`Mul`を引き算に変えると、反例を示して終了コード1で失敗します。

```console
$ lawful check ./...
FAIL  IntAdd assoc

1 of 1 laws are not proved:
group.go:31:5: IntAdd assoc (law at group.go:13:1): does not hold: counterexample a = 0, b = 0, c = 1
```

全体の例は[examples/group](examples/group)にあります。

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

- 法則は、interfaceと同じパッケージに置きます。埋め込んだinterfaceの法則も検査します。
- `//lawful:proof`の後の名前を省略すると、証明の名前は`Proofs.型名`です。
- `//lawful:proof`を付けていない実装は検査しません。

## 対応範囲

| | 対応 |
|---|---|
| 型 | `int64`、`bool` |
| 式 | 定数、引数、`+ - *`、比較、`&& \|\| !` |
| 文 | `if`、`return` |

それ以外（ループ、代入、割り算、関数呼び出し、ポインタ、`int`、`float64`など）はエラーになります。`int64`はLeanの`Int64`に対応し、オーバーフローはGoと同じく折り返します。

## 何を信頼しているか

- Goからの変換（`load.go`、`translate.go`、`lean.go`）、Leanのカーネル、Goコンパイラを信頼します。
- 検査のたびに定義を作り直すので、`lean/LawfulGen`が古くても結果は変わりません。
- `sorry`と、`propext`、`Classical.choice`、`Quot.sound`以外の公理に頼る証明は拒否します。`bv_decide`や`native_decide`の証明も対象です。
- 証明ファイルのコンパイル中は任意のコードが動きます。信頼できない証明ファイルは検査しないでください。
