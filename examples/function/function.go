// Package function claims laws directly for functions, without a type that
// implements an interface.
package function

import "github.com/cry999/go-lawful/examples/group"

// Max returns the larger of a and b. It is associative but has no inverses, so
// it is not a group.
func Max(a, b int64) int64 {
	if a < b {
		return b
	}
	return a
}

// Comm says that the order of the operands does not matter.
//
//lawful:law
func Comm[G comparable](mul func(G, G) G, a, b G) bool {
	return mul(a, b) == mul(b, a)
}

//lawful:proof Proofs.Max
func _(a, b, c int64) bool { return group.Assoc(Max, a, b, c) && Comm(Max, a, b) }

// Double returns twice a.
func Double(a int64) int64 { return a + a }

func add(a, b int64) int64 { return a + b }

// Hom says that f maps mulG to mulH.
//
//lawful:law
func Hom[G, H comparable](f func(G) H, mulG func(G, G) G, mulH func(H, H) H, a, b G) bool {
	return f(mulG(a, b)) == mulH(f(a), f(b))
}

//lawful:proof Proofs.Double
func _(a, b int64) bool { return Hom(Double, add, add, a, b) }
