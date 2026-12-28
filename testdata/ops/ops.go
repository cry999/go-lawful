// Package ops exercises every supported construct, so that a test can compare
// what Go computes with what the generated Lean computes.
package ops

type Interface interface {
	Add(a, b int64) int64
	Sub(a, b int64) int64
	Mul(a, b int64) int64
	Neg(a int64) int64
	Const(a int64) int64
	Precedence(a, b int64) int64
	Less(a, b int64) bool
	LessEq(a, b int64) bool
	Greater(a, b int64) bool
	GreaterEq(a, b int64) bool
	Equal(a, b int64) bool
	NotEqual(a, b int64) bool
	Logic(a, b int64, p, q bool) bool
	BoolEqual(p, q bool) bool
	Max(a, b int64) int64
	Clamp(a, b int64) int64
	FallThrough(a, b int64) int64
	Names(true, decide int64, _ bool, Int64 int64, 変数 int64) int64
}

//lawful:law
func all(g Interface, a, b int64, p, q bool) bool {
	return g.Add(a, b) == g.Sub(a, b) && g.Mul(a, b) == g.Neg(a) && g.Const(a) == g.Precedence(a, b) &&
		g.Less(a, b) && g.LessEq(a, b) && g.Greater(a, b) && g.GreaterEq(a, b) && g.Equal(a, b) &&
		g.NotEqual(a, b) && g.Logic(a, b, p, q) && g.BoolEqual(p, q) && g.Max(a, b) == g.Clamp(a, b) &&
		g.FallThrough(a, b) == g.Names(a, b, p, a, b)
}

type Ops struct{}

//lawful:proof
var _ Interface = Ops{}

const minInt64 = -1 << 63

func (Ops) Add(a, b int64) int64        { return a + b }
func (Ops) Sub(a, b int64) int64        { return a - b }
func (Ops) Mul(a, b int64) int64        { return a * b }
func (Ops) Neg(a int64) int64           { return -a }
func (Ops) Const(a int64) int64         { return a + minInt64 + int64(7)*(1<<40) - 'x' }
func (Ops) Precedence(a, b int64) int64 { return a - b - a*-b + 3 - (a - 1) }
func (Ops) Less(a, b int64) bool        { return a < b }
func (Ops) LessEq(a, b int64) bool      { return a <= b }
func (Ops) Greater(a, b int64) bool     { return a > b }
func (Ops) GreaterEq(a, b int64) bool   { return a >= b }
func (Ops) Equal(a, b int64) bool       { return a == b }
func (Ops) NotEqual(a, b int64) bool    { return a != b }
func (Ops) Logic(a, b int64, p, q bool) bool {
	return !p && a < b || q && (a != b) == p || p != q && true
}
func (Ops) BoolEqual(p, q bool) bool { return p == q }

func (Ops) Max(a, b int64) int64 {
	if a < b {
		return b
	}
	return a
}

func (Ops) Clamp(a, b int64) int64 {
	if a < 0 {
		return 0
	} else if a > b {
		return b
	} else {
		return a
	}
}

func (Ops) FallThrough(a, b int64) int64 {
	if a < b {
		if a == 0 {
			return 10
		}
	} else if b == 1 {
		return 20
	}
	return a - b
}

func (Ops) Names(true, decide int64, _ bool, Int64 int64, 変数 int64) int64 {
	if true == decide {
		return 1
	}
	return Int64 - 変数
}
