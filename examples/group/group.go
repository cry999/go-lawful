// Package group states the group laws as Go functions and claims that a few
// types satisfy them.
package group

// Group is a set with an associative operation, a unit and inverses.
type Group[G any] interface {
	Mul(a, b G) G
	One() G
	Inv(a G) G
}

//lawful:law
func assoc[G comparable](g Group[G], a, b, c G) bool {
	return g.Mul(g.Mul(a, b), c) == g.Mul(a, g.Mul(b, c))
}

//lawful:law
func leftOne[G comparable](g Group[G], a G) bool {
	return g.Mul(g.One(), a) == a
}

//lawful:law
func leftInv[G comparable](g Group[G], a G) bool {
	return g.Mul(g.Inv(a), a) == g.One()
}

// IntAdd is int64 under addition. Overflow wraps around, so it is a group.
type IntAdd struct{}

//lawful:proof Proofs.IntAdd
var _ Group[int64] = IntAdd{}

func (IntAdd) Mul(a, b int64) int64 { return a + b }
func (IntAdd) One() int64           { return 0 }
func (IntAdd) Inv(a int64) int64    { return -a }

// Xor is bool under exclusive or.
type Xor struct{}

//lawful:proof Proofs.Xor
var _ Group[bool] = Xor{}

func (Xor) Mul(a, b bool) bool { return a != b }
func (Xor) One() bool          { return false }
func (Xor) Inv(a bool) bool    { return a }
