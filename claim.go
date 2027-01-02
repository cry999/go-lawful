package lawful

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"
)

const funcClaimForm = "func _(a, b T) bool { return Law(f, a, b) }"

// claimedLaws reads a claim about functions, such as
//
//	//lawful:proof
//	func _(a, b, c int64) bool { return Assoc(add, a, b, c) }
//
// and adds its laws, which && may join, and functions to the target. Being Go
// code, the claim is type-checked, and editors can follow and rename the names
// in it. It returns the default name of the proofs.
func (l *loader) claimedLaws(t *Target, d proofDecl, methods map[string]*Func) string {
	sig := d.pkg.TypesInfo.Defs[d.fn.Name].Type().(*types.Signature)
	var result ast.Expr
	if d.fn.Body != nil && len(d.fn.Body.List) == 1 {
		if r, ok := d.fn.Body.List[0].(*ast.ReturnStmt); ok && len(r.Results) == 1 {
			result = r.Results[0]
		}
	}
	if d.fn.Name.Name != "_" || d.fn.Recv != nil || sig.TypeParams().Len() > 0 || result == nil {
		l.errorf(d.Pos(), "%sproof on a function needs the form: %s", directivePrefix, funcClaimForm)
		return ""
	}

	tr := &translator{loader: l, pkg: d.pkg, where: "claim"}
	objs := map[string]*types.Func{}
	var names []string
	function := func(e ast.Expr) *Func {
		f := l.claimedFunc(tr, e, objs, methods)
		if f != nil && !slices.Contains(names, f.Go) {
			names = append(names, f.Go)
		}
		return f
	}
	for _, e := range conjuncts(result) {
		call, _ := e.(*ast.CallExpr)
		var law *lawDecl
		if call != nil {
			if id := nameOf(call.Fun); id != nil {
				fn, _ := d.pkg.TypesInfo.Uses[id].(*types.Func)
				law = l.funcLaws[fn]
			}
		}
		if law == nil {
			l.errorf(e.Pos(), "%sproof on a function needs calls of laws that take functions, as in %s", directivePrefix, funcClaimForm)
			continue
		}
		app, values := tr.apply(call, law, function)
		if app == nil || !l.arbitrary(d, sig, values) {
			continue
		}
		if f := app.function(law.decl); f != nil {
			t.Laws = append(t.Laws, &Law{Func: *f, Pos: l.fset.Position(law.decl.Pos())})
		}
	}
	t.Impl = strings.Join(names, ", ")
	if len(names) == 0 {
		return ""
	}
	name := names[0][strings.LastIndex(names[0], ".")+1:]
	r, size := utf8.DecodeRuneInString(name)
	return string(unicode.ToUpper(r)) + name[size:]
}

// conjuncts splits e at &&.
func conjuncts(e ast.Expr) []ast.Expr {
	e = ast.Unparen(e)
	if b, ok := e.(*ast.BinaryExpr); ok && b.Op == token.LAND {
		return append(conjuncts(b.X), conjuncts(b.Y)...)
	}
	return []ast.Expr{e}
}

// arbitrary reports whether the values are distinct parameters of the claim.
// Anything else, as in Assoc(add, a, a, 0), would claim less than the law.
func (l *loader) arbitrary(d proofDecl, sig *types.Signature, values []value) bool {
	unused := slices.Collect(sig.Params().Variables())
	for _, v := range values {
		i := -1
		if id, ok := ast.Unparen(v.arg).(*ast.Ident); ok {
			i = slices.IndexFunc(unused, func(p *types.Var) bool { return d.pkg.TypesInfo.Uses[id] == p })
		}
		if i < 0 {
			l.errorf(v.arg.Pos(), "a claim must pass its own parameters to the law, each once, so that it covers all values: %s", funcClaimForm)
			return false
		}
		unused = slices.Delete(unused, i, i+1)
	}
	return true
}

// claimedFunc translates the function that a claim names.
func (l *loader) claimedFunc(tr *translator, e ast.Expr, objs map[string]*types.Func, methods map[string]*Func) *Func {
	var fn *types.Func
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		fn, _ = tr.pkg.TypesInfo.Uses[e].(*types.Func)
	case *ast.SelectorExpr:
		fn, _ = tr.pkg.TypesInfo.Uses[e.Sel].(*types.Func)
	}
	if fn == nil || fn.Signature().Recv() != nil || fn.Signature().TypeParams().Len() > 0 {
		l.errorf(e.Pos(), "unsupported function %s: only non-generic package-level functions are supported", types.ExprString(e))
		return nil
	}
	name := fn.Name()
	if prev := objs[name]; prev == fn {
		return methods[name] // nil if it failed before
	} else if prev != nil {
		l.errorf(e.Pos(), "two functions in this claim are named %s, which is not supported", name)
		return nil
	}
	objs[name] = fn
	p := l.pkgs[fn.Pkg().Path()]
	for _, f := range p.Syntax {
		for _, decl := range f.Decls {
			if decl, ok := decl.(*ast.FuncDecl); ok && p.TypesInfo.Defs[decl.Name] == fn {
				f := (&translator{loader: l, pkg: p, where: name}).function(decl)
				if f != nil {
					f.Go = types.ExprString(ast.Unparen(e))
					methods[name] = f
				}
				return f
			}
		}
	}
	l.errorf(e.Pos(), "cannot find the source of %s", name)
	return nil
}
