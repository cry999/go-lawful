package lawful

import (
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"slices"
	"unicode"
	"unicode/utf8"

	"golang.org/x/tools/go/packages"
)

// claim says that impl satisfies every law of iface. Both are nil for a claim
// about functions, which claimedLaws reads.
type claim struct {
	proofDecl // without a declaration if only uses make the claim
	iface     *types.Named
	impl      *types.Named
	root      bool  // made in a package that the user asked to check
	uses      []use // type arguments that rely on it
}

// use is a type argument that needs the laws of an interface.
type use struct {
	pos  token.Pos
	want types.Type
}

func (c *claim) declared() bool { return c.spec != nil || c.fn != nil }

// at returns where to report a problem with the claim: in the packages to
// check, if possible.
func (c *claim) at() token.Pos {
	if c.declared() && (c.root || len(c.uses) == 0) {
		return c.Pos()
	}
	return c.uses[0].pos
}

// group is the claims that share a file of proofs.
type group struct {
	claims []*claim
	module string // empty for functions, whose claim must be read first
	dep    bool   // the file is not for the packages to check to write
}

// groups joins the claims about each type that have the same proof name, so
// that no law is proved twice. It leaves out declarations in other packages
// that nothing relies on.
func (l *loader) groups() []*group {
	type key struct {
		dir, module string
		impl        *types.TypeName
	}
	var groups []*group
	byKey := map[key]*group{}
	add := func(c *claim, create bool) {
		before := len(l.errs)
		dir, ok := l.leanDir(c)
		var module string
		if ok {
			module, ok = l.module(c, c.impl.Obj().Name())
		}
		if !ok {
			if !create {
				l.errs = l.errs[:before]
			}
			return
		}
		k := key{dir, module, c.impl.Obj()}
		g := byKey[k]
		if g == nil {
			if !create {
				return
			}
			g = &group{module: module, dep: true}
			byKey[k] = g
			groups = append(groups, g)
		}
		g.claims = append(g.claims, c)
		if c.root && dir == moduleLean(c.pkg) {
			g.dep = false
		}
	}
	for _, c := range l.claims {
		if c.root || len(c.uses) > 0 {
			add(c, true)
		}
	}
	// A handwritten proof may cover all that the author of a type declares
	// next to it, and compiles only if all of that is defined.
	for _, c := range l.claims {
		if !c.root && len(c.uses) == 0 && c.pkg.Types == c.impl.Obj().Pkg() {
			add(c, false)
		}
	}
	return groups
}

// needed returns the places that need the laws of n itself.
func (l *loader) needed(g *group, n *types.Named) []token.Position {
	var found []token.Position
	add := func(pos token.Pos) {
		if p := l.fset.Position(pos); !slices.Contains(found, p) {
			found = append(found, p)
		}
	}
	for _, c := range g.claims {
		if c.root && c.declared() && l.implies(c.iface, n) {
			add(c.Pos())
		}
	}
	for _, c := range g.claims {
		for _, u := range c.uses {
			if l.implies(u.want, n) {
				add(u.pos)
			}
		}
	}
	return found
}

// moduleLean returns the directory for Lean files in the module of p, or "".
func moduleLean(p *packages.Package) string {
	if p == nil || p.Module == nil || p.Module.Dir == "" {
		return ""
	}
	return filepath.Join(p.Module.Dir, "lean")
}

// leanDir returns the directory with the proofs of a claim. That is in the
// module that makes the claim. A claim made only by a use falls back on a proof
// that the module of the type brings along.
func (l *loader) leanDir(c *claim) (string, bool) {
	own := moduleLean(c.pkg)
	if own == "" {
		l.errorf(c.at(), "package %s is not in a module, or its module is vendored", c.pkg.PkgPath)
		return "", false
	}
	if c.declared() {
		return own, true
	}
	file := moduleFile(defaultModule(c.impl.Obj().Name())) + ".lean"
	exists := func(dir string) bool {
		_, err := os.Stat(filepath.Join(dir, file))
		return err == nil
	}
	if theirs := moduleLean(l.pkgs[c.impl.Obj().Pkg().Path()]); theirs != "" && !exists(own) && exists(theirs) {
		return theirs, true
	}
	return own, true
}

// defaultModule names the proofs for a type or function.
func defaultModule(name string) string {
	r, size := utf8.DecodeRuneInString(name)
	return "Proofs." + string(unicode.ToUpper(r)) + name[size:]
}

// module returns the Lean module with the proofs of a claim about name.
func (l *loader) module(c *claim, name string) (string, bool) {
	module, pos := "", c.at()
	if c.directive != nil {
		_, module = splitDirective(c.directive)
	}
	if module == "" {
		module = defaultModule(name)
	} else {
		pos = c.directive.Pos()
	}
	if !moduleRE.MatchString(module) {
		l.errorf(pos, "bad proof name %q: want Proofs.Name, with each part starting with A-Z; set it with %sproof on a declaration", module, directivePrefix)
		return "", false
	}
	return module, true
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

// checkUses finds the type arguments in a package that rely on laws, and
// reports lawful interfaces used as ordinary types, whose values could be of
// any type with the right methods.
func (l *loader) checkUses(p *packages.Package) {
	allowed := map[*ast.Ident]bool{}
	for _, laws := range l.laws {
		for _, d := range laws {
			if d.pkg == p {
				allow(allowed, d.ifaceType)
			}
		}
	}
	for _, d := range l.declared[p.PkgPath] {
		if d.spec != nil && d.spec.Type != nil {
			allow(allowed, d.spec.Type) // claim reports any mistake in it
		}
	}
	for _, f := range p.Syntax {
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
					l.errorf(n.Pos(), "%s has laws, so it can only be used as a type constraint, as in func F[Op %[1]s]: a value of this type could be of a type that breaks them", n.Name)
				}
				if inst, ok := p.TypesInfo.Instances[n]; ok {
					l.checkInstance(p, n, inst.TypeArgs)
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

// checkInstance makes each type argument of a generic function or type a claim
// that it satisfies the laws of its constraint, unless there is one already.
func (l *loader) checkInstance(p *packages.Package, id *ast.Ident, args *types.TypeList) {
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
			impl := implementation(arg)
			if impl == nil {
				l.errorf(id.Pos(), "%s needs a proof that %s satisfies the laws of %s, but %s", id.Name, show(arg), show(want), implementationRule)
				continue
			}
			i := slices.IndexFunc(l.claims, func(c *claim) bool {
				return types.Identical(c.impl, impl) && l.implies(c.iface, want)
			})
			if i < 0 {
				i = len(l.claims)
				l.claims = append(l.claims, &claim{proofDecl: proofDecl{pkg: p}, iface: want.(*types.Named), impl: impl, root: true})
			}
			l.claims[i].uses = append(l.claims[i].uses, use{id.Pos(), want})
		}
	}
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
