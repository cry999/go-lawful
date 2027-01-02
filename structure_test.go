package lawful

import (
	"slices"
	"testing"
)

// TestStructures checks which structures a target has, and that each counts
// the laws it embeds.
func TestStructures(t *testing.T) {
	targets, err := Load(project(t, map[string]string{"p.go": `package p

type Magma[G any] interface{ Mul(a, b G) G }

type Monoid[G any] interface {
	Magma[G]
	One() G
}

//lawful:law
func one[G comparable](m Monoid[G], a G) bool { return m.Mul(m.One(), a) == a }

type Comm[G any] interface{ Magma[G] }

//lawful:law
func comm[G comparable](c Comm[G], a, b G) bool { return c.Mul(a, b) == c.Mul(b, a) }

// CommMonoid has no law of its own.
type CommMonoid[G any] interface {
	Monoid[G]
	Comm[G]
}

type T struct{}

//lawful:proof
var _ CommMonoid[int64] = T{}

func (T) Mul(a, b int64) int64 { return a + b }
func (T) One() int64           { return 0 }
`}), "./...")
	if err != nil {
		t.Fatal(err)
	}
	var got []string
	for _, s := range targets[0].Structures {
		got = append(got, s.Name+":")
		for _, l := range s.Laws {
			got = append(got, l.Structure+"."+l.Name)
		}
	}
	want := []string{"CommMonoid:", "Monoid.one", "Comm.comm", "Monoid:", "Monoid.one", "Comm:", "Comm.comm"}
	if !slices.Equal(got, want) {
		t.Errorf("got %v, want %v", got, want)
	}
}
