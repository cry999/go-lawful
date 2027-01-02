// Package group states the group laws as Go functions and claims that a few
// types satisfy them.
package group

// Group is a set with an associative operation, a unit and inverses.
type Group[G any] interface {
	Mul(a, b G) G
	One() G
	Inv(a G) G
}

// Assoc is a law of an operation alone. It can be claimed for a function, and
// laws of interfaces can use it.
//
//lawful:law
func Assoc[G comparable](mul func(G, G) G, a, b, c G) bool {
	return mul(mul(a, b), c) == mul(a, mul(b, c))
}

//lawful:law
func assoc[G comparable](g Group[G], a, b, c G) bool {
	return Assoc(g.Mul, a, b, c)
}

//lawful:law
func leftOne[G comparable](g Group[G], a G) bool {
	return g.Mul(g.One(), a) == a
}

//lawful:law
func leftInv[G comparable](g Group[G], a G) bool {
	return g.Mul(g.Inv(a), a) == g.One()
}

// AbelianGroup is a group whose operation commutes. Go cannot tell it from
// Group, because the methods are the same, but lawful does.
type AbelianGroup[G any] interface {
	Group[G]
}

//lawful:law
func comm[G comparable](g AbelianGroup[G], a, b G) bool {
	return g.Mul(a, b) == g.Mul(b, a)
}

// Sum combines xs with Op. The constraint says that Op must be a group, and
// lawful proves that for T wherever it finds a call such as Sum[T](xs).
func Sum[Op Group[G], G any](xs []G) G {
	var op Op
	total := op.One()
	for _, x := range xs {
		total = op.Mul(total, x)
	}
	return total
}

// IntAdd is int64 under addition. Overflow wraps around, so it is a group.
type IntAdd struct{}

var _ AbelianGroup[int64] = IntAdd{}

func (IntAdd) Mul(a, b int64) int64 { return a + b }
func (IntAdd) One() int64           { return 0 }
func (IntAdd) Inv(a int64) int64    { return -a }

// Total adds up xs. This use alone would make lawful prove that IntAdd is a
// Group; the declaration above adds AbelianGroup.
func Total(xs []int64) int64 { return Sum[IntAdd](xs) }

// Xor is bool under exclusive or.
type Xor struct{}

var _ Group[bool] = Xor{}

func (Xor) Mul(a, b bool) bool { return a != b }
func (Xor) One() bool          { return false }
func (Xor) Inv(a bool) bool    { return a }
