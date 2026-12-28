package group

import (
	"testing"
	"testing/quick"
)

// The laws are ordinary functions, so they also serve as random tests.
func TestIntAddRandom(t *testing.T) {
	for name, law := range map[string]any{
		"assoc":   func(a, b, c int64) bool { return assoc(IntAdd{}, a, b, c) },
		"leftOne": func(a int64) bool { return leftOne(IntAdd{}, a) },
		"leftInv": func(a int64) bool { return leftInv(IntAdd{}, a) },
	} {
		if err := quick.Check(law, nil); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
}
