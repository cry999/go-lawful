package lawful

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// claim is what a proofDecl says: impl satisfies every law of iface. Both are
// nil for a claim about functions, which claimedLaws reads.
type claim struct {
	proofDecl
	iface *types.Named
	impl  *types.Named
	root  bool // declared in a package that the user asked to check
	used  bool // relied on by a type argument
}

// lawful returns the interfaces with laws that t consists of: t itself and
// those it embeds, at any depth. It is empty if t is not an interface.
func (l *loader) lawful(t types.Type) []*types.Named {
	return slices.DeleteFunc(interfaces(t), func(n *types.Named) bool { return len(l.laws[n.Origin().Obj()]) == 0 })
}

// interfaces returns t, if it is a named interface, and the named interfaces
// that it embeds, at any depth.
func interfaces(t types.Type) []*types.Named {
	var found []*types.Named
	var visit func(types.Type)
	visit = func(t types.Type) {
		t = types.Unalias(t)
		n, named := t.(*types.Named)
		if named {
			if slices.ContainsFunc(found, func(f *types.Named) bool { return types.Identical(f, n) }) {
				return
			}
			t = n.Underlying()
			if types.IsInterface(t) {
				found = append(found, n)
			}
		}
		// A type parameter is not an interface here, although its underlying
		// type is one.
		if i, ok := t.(*types.Interface); ok {
			for e := range i.EmbeddedTypes() {
				visit(e)
			}
		}
	}
	visit(t)
	return found
}

// checkUses reports the places in a package that rely on laws without a proof:
// type arguments that lack one, and lawful interfaces used as ordinary types,
// whose values could be of any type with the right methods.
func (l *loader) checkUses(p *packages.Package, claims []*claim) {
	allowed := map[*ast.Ident]bool{}
	for _, laws := range l.laws {
		for _, d := range laws {
			if d.pkg == p {
				allow(allowed, d.ifaceType)
			}
		}
	}
	for _, f := range p.Syntax {
		l.checkAssertions(p, f, allowed)
		ast.Inspect(f, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.FuncType:
				allowConstraints(allowed, n.TypeParams)
			case *ast.TypeSpec:
				allowConstraints(allowed, n.TypeParams)
				if _, literal := ast.Unparen(n.Type).(*ast.InterfaceType); literal || n.Assign.IsValid() {
					allow(allowed, n.Type)
				} else if id := nameOf(n.Type); id != nil && len(l.lawful(p.TypesInfo.TypeOf(n.Type))) > 0 {
					allowed[id] = true
					l.errorf(id.Pos(), "%s would lose the laws of %s; embed it instead: type %[1]s interface{ %[2]s }", n.Name.Name, types.ExprString(n.Type))
				}
			case *ast.Ident:
				obj, ok := p.TypesInfo.Uses[n].(*types.TypeName)
				if ok && !allowed[n] && len(l.lawful(obj.Type())) > 0 {
					l.errorf(n.Pos(), "%s has laws, so it can only be used as a type constraint, as in func F[Op %[1]s]: a value of this type could be of a type without a proof", n.Name)
				}
				if inst, ok := p.TypesInfo.Instances[n]; ok {
					l.checkInstance(p, n, inst.TypeArgs, claims)
				}
			}
			return true
		})
	}
}

// nameOf returns the identifier that names the type or function e, if any.
func nameOf(e ast.Expr) *ast.Ident {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		return e
	case *ast.SelectorExpr:
		return e.Sel
	case *ast.IndexExpr:
		return nameOf(e.X)
	case *ast.IndexListExpr:
		return nameOf(e.X)
	}
	return nil
}

// allow records that e, or what it embeds if it is an interface literal, is in
// a place where an interface with laws may be named. Type arguments are not.
func allow(allowed map[*ast.Ident]bool, e ast.Expr) {
	if i, ok := ast.Unparen(e).(*ast.InterfaceType); ok {
		for _, f := range i.Methods.List {
			if len(f.Names) == 0 {
				allow(allowed, f.Type)
			}
		}
	} else if id := nameOf(e); id != nil {
		allowed[id] = true
	}
}

func allowConstraints(allowed map[*ast.Ident]bool, params *ast.FieldList) {
	if params != nil {
		for _, f := range params.List {
			allow(allowed, f.Type)
		}
	}
}

// checkInstance requires that each type argument of a generic function or type
// satisfies the laws of its constraint.
func (l *loader) checkInstance(p *packages.Package, id *ast.Ident, args *types.TypeList, claims []*claim) {
	var params *types.TypeParamList
	switch t := p.TypesInfo.Uses[id].Type().(type) {
	case *types.Signature:
		params = t.TypeParams()
	case *types.Named:
		params = t.TypeParams()
	case *types.Alias:
		params = t.TypeParams()
	}
	if params.Len() != args.Len() {
		l.errorf(id.Pos(), "cannot tell the type parameters of %s (a bug in lawful)", id.Name)
		return
	}
	bind := map[*types.TypeParam]types.Type{}
	for i := range params.Len() {
		bind[params.At(i)] = args.At(i)
	}
	show := func(t types.Type) string { return types.TypeString(t, types.RelativeTo(p.Types)) }
	for i, arg := range slices.Collect(args.Types()) {
		arg = types.Unalias(arg)
		for _, generic := range l.lawful(params.At(i).Constraint()) {
			want, ok := substitute(generic, bind)
			if !ok {
				l.errorf(id.Pos(), "%s: the constraint %s is not supported", id.Name, show(generic))
				continue
			}
			if tp, ok := arg.(*types.TypeParam); ok {
				if !l.implies(tp.Constraint(), want) {
					l.errorf(id.Pos(), "%s needs the laws of %s, which the constraint of %s does not include", id.Name, show(want), show(arg))
				}
				continue
			}
			i := slices.IndexFunc(claims, func(c *claim) bool {
				return types.Identical(c.impl, arg) && l.implies(c.iface, want)
			})
			if i < 0 {
				l.errorf(id.Pos(), "%s needs a proof that %s satisfies the laws of %s; declare it with %sproof", id.Name, show(arg), show(want), directivePrefix)
				continue
			}
			claims[i].used = true
		}
	}
}

// checkAssertions allows the interfaces in `var _ Interface = Type{}` if it is
// marked as a proof. If it is not, it reports that the mark is missing.
func (l *loader) checkAssertions(p *packages.Package, f *ast.File, allowed map[*ast.Ident]bool) {
	for _, decl := range f.Decls {
		decl, ok := decl.(*ast.GenDecl)
		if !ok || decl.Tok != token.VAR {
			continue
		}
		for _, s := range decl.Specs {
			spec := s.(*ast.ValueSpec)
			doc := spec.Doc
			if !decl.Lparen.IsValid() {
				doc = decl.Doc
			}
			if spec.Type == nil {
				continue
			}
			if hasProof(doc) {
				allow(allowed, spec.Type) // claim reports any mistake in it
				continue
			}
			if len(spec.Names) != 1 || spec.Names[0].Name != "_" || len(spec.Values) != 1 || len(l.lawful(p.TypesInfo.TypeOf(spec.Type))) == 0 {
				continue
			}
			// Only what claim accepts, so that the advice works.
			impl, ok := types.Unalias(p.TypesInfo.TypeOf(spec.Values[0])).(*types.Named)
			_, named := types.Unalias(p.TypesInfo.TypeOf(spec.Type)).(*types.Named)
			if !ok || !named || types.IsInterface(impl) || impl.TypeArgs().Len() > 0 {
				continue
			}
			allow(allowed, spec.Type)
			l.errorf(spec.Pos(), "%s has laws, but nothing proves them for %s; add %sproof on the line above this declaration",
				types.ExprString(spec.Type), impl.Obj().Name(), directivePrefix)
		}
	}
}

func hasProof(doc *ast.CommentGroup) bool {
	return doc != nil && slices.ContainsFunc(doc.List, func(c *ast.Comment) bool {
		verb, _ := splitDirective(c)
		return strings.HasPrefix(c.Text, directivePrefix) && verb == "proof"
	})
}

// implies reports whether the laws of the interface t include those of want.
func (l *loader) implies(t types.Type, want types.Type) bool {
	return slices.ContainsFunc(l.lawful(t), func(n *types.Named) bool { return types.Identical(n, want) })
}

// substitute replaces type parameters in t. It reports false for types that it
// cannot handle.
func substitute(t types.Type, bind map[*types.TypeParam]types.Type) (types.Type, bool) {
	switch t := types.Unalias(t).(type) {
	case *types.TypeParam:
		if b, ok := bind[t]; ok {
			return b, true
		}
		return t, true // belongs to an enclosing declaration
	case *types.Basic:
		return t, true
	case *types.Pointer:
		e, ok := substitute(t.Elem(), bind)
		return types.NewPointer(e), ok
	case *types.Slice:
		e, ok := substitute(t.Elem(), bind)
		return types.NewSlice(e), ok
	case *types.Named:
		if t.TypeArgs().Len() == 0 {
			return t, true
		}
		var args []types.Type
		for a := range t.TypeArgs().Types() {
			s, ok := substitute(a, bind)
			if !ok {
				return nil, false
			}
			args = append(args, s)
		}
		n, err := types.Instantiate(nil, t.Origin(), args, false)
		return n, err == nil
	}
	return nil, false
}
