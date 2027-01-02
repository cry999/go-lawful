// Package lawful checks that Go types satisfy the algebraic laws attached to
// the interfaces they implement, and that functions satisfy the laws claimed
// for them. Laws are ordinary Go functions; the checker
// translates them, together with the methods and functions, to Lean 4 and
// requires a proof for each one.
//
// The pipeline is Go source -> IR -> Lean -> check. Anything that the
// translation does not cover is an error, never a silent pass.
package lawful

import "go/token"

// Type is a Go type that the IR can express.
type Type int

const (
	Int64 Type = iota + 1 // wrapping 64-bit integer
	Bool
)

// Target is what shares one file of proofs: the claims that a type satisfies
// every law of some interfaces, or that functions satisfy the laws they are
// passed to. Declarations make claims, and so do type arguments.
type Target struct {
	Pos     token.Position // the first claim
	Module  string         // Lean name of the proofs, such as "Proofs.IntAdd"
	LeanDir string         // directory that holds the Lean files
	Impl    string         // Go name of the implementing type, or of the functions
	// The interfaces and those with laws that they embed; empty for functions.
	Structures []Structure
	Declared   bool    // some claim is a declaration, not only type arguments
	Dep        bool    // the proofs belong to a package that is not checked itself
	Methods    []*Func // the methods or functions that the laws are about
	Laws       []*Law
}

// Structure is an interface that stands for an algebraic structure.
type Structure struct {
	Name string
	Laws []*Law // including those of embedded interfaces
}

// Func is a pure, total function. Its body is a single expression because the
// supported subset has no loops, assignments or effects.
type Func struct {
	Name   string // unique within the target
	Go     string // how Go code refers to it, such as IntAdd.Mul
	Params []Param
	Result Type
	Body   Expr
}

// Law is a boolean function that must hold for all arguments.
type Law struct {
	Func
	Pos       token.Position
	Structure string // name of the structure that declares it; empty for functions
	// The declarations and type arguments in the packages to check that need
	// the law. Empty for functions, and if only a dependency claims it.
	Needed []token.Position
}

// Param is a function parameter. Lean is unique within the function and is
// never a name that generated code uses for anything else.
type Param struct {
	Go   string
	Lean string
	Type Type
}

// Expr is an expression of the IR.
type Expr interface{ isExpr() }

type (
	// IntLit is an int64 constant in decimal.
	IntLit struct{ Value string }
	// BoolLit is a bool constant.
	BoolLit struct{ Value bool }
	// Var refers to a parameter by its Lean name.
	Var struct{ Name string }
	// Call calls one of the target's Methods.
	Call struct {
		Method string
		Args   []Expr
	}
	// Unary is - on int64 or ! on bool.
	Unary struct {
		Op token.Token
		X  Expr
	}
	// Binary is + - * == != < <= > >= && or ||.
	Binary struct {
		Op   token.Token
		X, Y Expr
	}
	// If chooses between two expressions.
	If struct{ Cond, Then, Else Expr }
)

func (IntLit) isExpr()  {}
func (BoolLit) isExpr() {}
func (Var) isExpr()     {}
func (Call) isExpr()    {}
func (Unary) isExpr()   {}
func (Binary) isExpr()  {}
func (If) isExpr()      {}
