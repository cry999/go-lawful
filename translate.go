package lawful

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"regexp"
	"slices"

	"golang.org/x/tools/go/packages"
)

// translator turns one Go function into the IR. It accepts a list of known
// constructs and reports everything else.
type translator struct {
	*loader
	pkg    *packages.Package
	where  string
	bind   map[*types.TypeParam]types.Type // laws only
	iface  types.Object                    // laws only: the implementation parameter
	method func(name string, pos token.Pos) *Func
	vars   map[types.Object]Param
	failed bool
}

func (t *translator) unsupported(pos token.Pos, format string, args ...any) {
	t.failed = true
	t.errorf(pos, "%s: %s", t.where, fmt.Sprintf(format, args...))
}

func (t *translator) function(decl *ast.FuncDecl) *Func {
	if decl.Body == nil {
		t.unsupported(decl.Pos(), "function has no Go body")
		return nil
	}
	sig := t.pkg.TypesInfo.Defs[decl.Name].Type().(*types.Signature)
	if sig.Variadic() || sig.Results().Len() != 1 {
		t.unsupported(decl.Pos(), "only functions with fixed parameters and one result are supported")
		return nil
	}
	f := &Func{Name: decl.Name.Name, Result: t.typ(decl.Pos(), sig.Results().At(0).Type())}
	t.vars = map[types.Object]Param{}
	i := 0
	for v := range sig.Params().Variables() {
		if v == t.iface {
			continue
		}
		p := Param{Go: v.Name(), Lean: leanVar(v.Name(), i), Type: t.typ(v.Pos(), v.Type())}
		i++
		f.Params = append(f.Params, p)
		t.vars[v] = p
	}
	if t.failed {
		return nil
	}
	f.Body = t.stmts(decl.Body.List, decl.Body.Rbrace)
	if t.failed {
		return nil
	}
	return f
}

func (t *translator) typ(pos token.Pos, typ types.Type) Type {
	typ = types.Unalias(typ)
	if tp, ok := typ.(*types.TypeParam); ok && t.bind[tp] != nil {
		typ = types.Unalias(t.bind[tp])
	}
	switch {
	case isBasic(typ, types.Int64):
		return Int64
	case isBasic(typ, types.Bool, types.UntypedBool):
		return Bool
	}
	t.unsupported(pos, "type %s is not supported (only int64 and bool are)", typ)
	return 0
}

// stmts translates a statement list whose execution starts at the first
// statement. Every path must end in a return.
func (t *translator) stmts(list []ast.Stmt, end token.Pos) Expr {
	if len(list) == 0 {
		t.unsupported(end, "missing return")
		return nil
	}
	switch s := list[0].(type) {
	case *ast.ReturnStmt:
		if len(s.Results) != 1 {
			t.unsupported(s.Pos(), "return without a value is not supported")
			return nil
		}
		return t.expr(s.Results[0])
	case *ast.BlockStmt:
		return t.stmts(slices.Concat(s.List, list[1:]), end)
	case *ast.IfStmt:
		if s.Init != nil {
			t.unsupported(s.Init.Pos(), "if with an init statement is not supported")
			return nil
		}
		cond := t.expr(s.Cond)
		// Statements after the if run only on branches that fall through.
		then := t.stmts(slices.Concat(s.Body.List, list[1:]), end)
		rest := list[1:]
		if s.Else != nil {
			rest = slices.Concat([]ast.Stmt{s.Else}, rest)
		}
		if t.failed { // avoids reporting the shared tail twice
			return nil
		}
		return If{cond, then, t.stmts(rest, end)}
	default:
		t.unsupported(s.Pos(), "%s is not supported (only if and return are)", describe(s))
		return nil
	}
}

func (t *translator) expr(e ast.Expr) Expr {
	info := t.pkg.TypesInfo
	if p, ok := e.(*ast.ParenExpr); ok {
		return t.expr(p.X)
	}
	if tv := info.Types[e]; tv.Value != nil {
		switch t.typ(e.Pos(), tv.Type) {
		case Int64:
			return IntLit{constant.ToInt(tv.Value).ExactString()}
		case Bool:
			return BoolLit{constant.BoolVal(tv.Value)}
		}
		return nil
	}
	switch e := e.(type) {
	case *ast.Ident:
		if p, ok := t.vars[info.Uses[e]]; ok {
			return Var{p.Lean}
		}
		t.unsupported(e.Pos(), "%s is not a parameter or a constant", e.Name)
	case *ast.UnaryExpr:
		t.typ(e.Pos(), info.TypeOf(e.X))
		if e.Op == token.SUB || e.Op == token.NOT {
			return Unary{e.Op, t.expr(e.X)}
		}
		t.unsupported(e.OpPos, "operator %s is not supported", e.Op)
	case *ast.BinaryExpr:
		t.typ(e.X.Pos(), info.TypeOf(e.X))
		t.typ(e.Y.Pos(), info.TypeOf(e.Y))
		switch e.Op {
		case token.ADD, token.SUB, token.MUL, token.LAND, token.LOR,
			token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
			return Binary{e.Op, t.expr(e.X), t.expr(e.Y)}
		}
		t.unsupported(e.OpPos, "operator %s is not supported", e.Op)
	case *ast.CallExpr:
		return t.call(e)
	default:
		t.unsupported(e.Pos(), "%s is not supported", describe(e))
	}
	return nil
}

// call accepts only calls of the interface parameter's methods in a law.
func (t *translator) call(e *ast.CallExpr) Expr {
	if sel, ok := e.Fun.(*ast.SelectorExpr); ok && t.iface != nil {
		if x, ok := sel.X.(*ast.Ident); ok && t.pkg.TypesInfo.Uses[x] == t.iface {
			f := t.method(sel.Sel.Name, sel.Pos())
			if f == nil {
				t.failed = true // implMethod reported the reason
				return nil
			}
			if len(e.Args) != len(f.Params) {
				t.unsupported(e.Pos(), "unsupported argument list")
				return nil
			}
			c := Call{Method: f.Name}
			for _, a := range e.Args {
				c.Args = append(c.Args, t.expr(a))
			}
			return c
		}
	}
	t.unsupported(e.Pos(), "function calls are not supported (a law may call only methods of its interface parameter)")
	return nil
}

func describe(n ast.Node) string {
	switch n.(type) {
	case *ast.ForStmt, *ast.RangeStmt:
		return "a loop"
	case *ast.AssignStmt, *ast.IncDecStmt:
		return "an assignment"
	case *ast.DeclStmt:
		return "a local declaration"
	case *ast.GoStmt:
		return "a goroutine"
	case *ast.StarExpr:
		return "a pointer"
	}
	return fmt.Sprintf("%T", n)[len("*ast."):]
}

var plainName = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9]*$`)

// reserved holds every word that generated Lean uses with a fixed meaning,
// and Lean's keywords. A Go parameter may legally be called true or decide,
// and must not capture them.
var reserved = map[string]bool{}

func init() {
	for _, w := range []string{
		"Int64", "Bool", "Prop", "Type", "Sort", "Proofs", "LawfulGen", "LawfulAuto", "true", "false", "decide",
		"if", "then", "else", "fun", "def", "theorem", "namespace", "end", "import", "let", "have", "show", "from",
		"by", "do", "in", "at", "with", "match", "where", "forall", "exists", "open", "section", "variable",
		"universe", "instance", "class", "structure", "inductive", "abbrev", "axiom", "example", "macro", "syntax",
		"notation", "infix", "infixl", "infixr", "prefix", "postfix", "private", "protected", "partial", "unsafe",
		"noncomputable", "mutual", "return", "for", "unless", "try", "catch", "finally", "nomatch", "nofun",
		"suffices", "calc", "deriving", "extends", "attribute", "export", "set_option", "opaque", "local", "scoped",
		"termination_by", "decreasing_by", "public", "meta", "module", "initialize", "elab", "rec", "mut", "is",
		"some", "none", "ints", "bools",
	} {
		reserved[w] = true
	}
}

// leanVar names a parameter. Renamed parameters end in _i, which a plain name
// cannot, so the result is unique within the function.
func leanVar(name string, i int) string {
	if plainName.MatchString(name) && !reserved[name] {
		return name
	}
	return fmt.Sprintf("x_%d", i)
}

func sortedKeys[K cmp.Ordered, V any](m map[K]V) []K { return slices.Sorted(maps.Keys(m)) }
