package lawful

import (
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// Error is a problem at a position in Go source.
type Error struct {
	Pos token.Position
	Msg string
}

func (e *Error) Error() string { return fmt.Sprintf("%s: %s", e.Pos, e.Msg) }

const directivePrefix = "//lawful:"

var (
	moduleRE = regexp.MustCompile(`^Proofs(\.[A-Z][A-Za-z0-9_]*)+$`)
	// A directive with a space after // is an ordinary comment to Go, so the
	// law would be skipped without a word.
	spacedRE = regexp.MustCompile(`^//\s+lawful:(law|proof)(\s+[\w.]+)?\s*$`)
)

type loader struct {
	fset *token.FileSet
	pkgs map[string]*packages.Package
	laws map[*types.TypeName][]*lawDecl // by interface
	// Laws without an interface: they hold or not for the functions passed.
	funcLaws map[*types.Func]*lawDecl
	claims   []*claim               // about types: declared ones, then those that uses imply
	declared map[string][]proofDecl // by package path
	errs     []error
}

type lawDecl struct {
	pkg  *packages.Package
	decl *ast.FuncDecl
	// The rest is for laws of an interface only.
	iface     *ast.Ident // the parameter that stands for the implementation
	ifaceType ast.Expr
	params    []*types.TypeParam
}

type proofDecl struct {
	pkg       *packages.Package
	directive *ast.Comment   // nil if the declaration is not marked
	spec      *ast.ValueSpec // a claim about a type, or
	fn        *ast.FuncDecl  // a claim about functions
}

func (d proofDecl) Pos() token.Pos {
	if d.fn != nil {
		return d.fn.Pos()
	}
	return d.spec.Pos()
}

// Load finds what the packages that match patterns claim, and translates the
// laws and the methods or functions concerned to the IR. Claims are made by
// declarations, `var _ Interface = Type{}` and `//lawful:proof`, and by every
// type argument whose constraint has laws. Declarations in other packages that
// these uses rely on are loaded too.
func Load(dir string, patterns ...string) ([]*Target, error) {
	fset := token.NewFileSet()
	roots, err := packages.Load(&packages.Config{
		Dir:  dir,
		Fset: fset,
		Mode: packages.NeedName | packages.NeedFiles | packages.NeedCompiledGoFiles | packages.NeedImports |
			packages.NeedDeps | packages.NeedTypes | packages.NeedSyntax | packages.NeedTypesInfo | packages.NeedModule,
	}, patterns...)
	if err != nil {
		return nil, err
	}
	l := &loader{fset: fset, pkgs: map[string]*packages.Package{}, laws: map[*types.TypeName][]*lawDecl{}, funcLaws: map[*types.Func]*lawDecl{}, declared: map[string][]proofDecl{}}
	packages.Visit(roots, nil, func(p *packages.Package) {
		l.pkgs[p.PkgPath] = p
		for _, e := range p.Errors {
			l.errs = append(l.errs, e)
		}
	})
	if len(l.errs) > 0 {
		return nil, errors.Join(l.errs...)
	}

	// Whether a declaration is a claim depends on the laws of every package.
	for _, path := range sortedKeys(l.pkgs) {
		l.declared[path] = l.scan(l.pkgs[path])
	}
	var funcClaims []*claim
	for _, path := range sortedKeys(l.pkgs) {
		p := l.pkgs[path]
		root := slices.Contains(roots, p)
		l.declared[path] = slices.DeleteFunc(l.declared[path], func(d proofDecl) bool { return d.directive == nil && !l.asserts(d) })
		for _, d := range l.declared[path] {
			if d.fn != nil {
				if root { // nothing can rely on it, so skip it elsewhere
					funcClaims = append(funcClaims, &claim{proofDecl: d, root: true})
				}
				continue
			}
			before := len(l.errs)
			c := l.claim(d)
			if c != nil {
				c.root = root
				l.claims = append(l.claims, c)
			} else if !root { // a use of it is judged on its own
				l.errs = l.errs[:before]
			}
		}
		if root {
			l.rejectTestDirectives(p)
		}
	}
	// Prefer claims that are checked anyway.
	slices.SortStableFunc(l.claims, func(a, b *claim) int {
		if a.root == b.root {
			return 0
		} else if a.root {
			return -1
		}
		return 1
	})
	for _, path := range sortedKeys(l.pkgs) {
		if p := l.pkgs[path]; slices.Contains(roots, p) {
			l.checkUses(p)
		}
	}
	groups := l.groups()
	for _, c := range funcClaims {
		groups = append(groups, &group{claims: []*claim{c}})
	}
	var targets []*Target
	seen := map[[2]string]token.Position{}
	for _, g := range groups {
		t := l.target(g)
		if t == nil {
			continue
		}
		key := [2]string{t.LeanDir, t.Module}
		if prev, dup := seen[key]; dup {
			l.errs = append(l.errs, &Error{t.Pos, fmt.Sprintf("%s is already used at %s; name the proof for %s with %sproof Proofs.Name on its declaration", t.Module, prev, t.Impl, directivePrefix)})
			continue
		}
		seen[key] = t.Pos
		targets = append(targets, t)
	}
	if len(l.errs) > 0 {
		return nil, errors.Join(l.errs...)
	}
	return targets, nil
}

func (l *loader) errorf(pos token.Pos, format string, args ...any) {
	l.errs = append(l.errs, &Error{l.fset.Position(pos), fmt.Sprintf(format, args...)})
}

// scan collects the laws and proofs of a package, and rejects any directive
// that is not attached to a declaration that can carry it. The proofs include
// unmarked `var _ T = x`, which are claims only if T has laws.
func (l *loader) scan(p *packages.Package) []proofDecl {
	var proofs []proofDecl
	for _, f := range p.Syntax {
		pending := map[*ast.Comment]bool{}
		for _, g := range f.Comments {
			for _, c := range g.List {
				if strings.HasPrefix(c.Text, directivePrefix) {
					pending[c] = true
				} else if spacedRE.MatchString(c.Text) {
					l.errorf(c.Pos(), "remove the space after // to make this a lawful directive")
				}
			}
		}
		take := func(doc *ast.CommentGroup, verb string) *ast.Comment {
			if doc == nil {
				return nil
			}
			for _, c := range doc.List {
				if got, _ := splitDirective(c); pending[c] && got == verb {
					delete(pending, c)
					return c
				}
			}
			return nil
		}
		for _, decl := range f.Decls {
			switch decl := decl.(type) {
			case *ast.FuncDecl:
				if c := take(decl.Doc, "law"); c != nil {
					l.law(p, decl, c)
				}
				if c := take(decl.Doc, "proof"); c != nil {
					proofs = append(proofs, proofDecl{pkg: p, directive: c, fn: decl})
				}
			case *ast.GenDecl:
				if decl.Tok != token.VAR {
					continue
				}
				for _, s := range decl.Specs {
					spec := s.(*ast.ValueSpec)
					doc := spec.Doc
					if !decl.Lparen.IsValid() {
						doc = decl.Doc
					}
					c := take(doc, "proof")
					if c != nil || len(spec.Names) == 1 && spec.Names[0].Name == "_" && spec.Type != nil && len(spec.Values) == 1 {
						proofs = append(proofs, proofDecl{pkg: p, directive: c, spec: spec})
					}
				}
			}
		}
		for _, g := range f.Comments {
			for _, c := range g.List {
				if !pending[c] {
					continue
				}
				switch verb, _ := splitDirective(c); verb {
				case "law":
					l.errorf(c.Pos(), "%slaw must be in the doc comment of a function, once", directivePrefix)
				case "proof":
					l.errorf(c.Pos(), "%sproof must be in the doc comment of a single package-level var or func, once", directivePrefix)
				default:
					l.errorf(c.Pos(), "unknown directive %s%s", directivePrefix, verb)
				}
			}
		}
	}
	return proofs
}

// rejectTestDirectives reports directives in _test.go files, which are not
// loaded and would otherwise be ignored.
func (l *loader) rejectTestDirectives(p *packages.Package) {
	if len(p.GoFiles) == 0 {
		return
	}
	files, err := filepath.Glob(filepath.Join(filepath.Dir(p.GoFiles[0]), "*_test.go"))
	if err != nil {
		l.errs = append(l.errs, err)
	}
	for _, name := range files {
		f, err := parser.ParseFile(l.fset, name, nil, parser.ParseComments)
		if err != nil {
			l.errs = append(l.errs, err)
			continue
		}
		for _, g := range f.Comments {
			for _, c := range g.List {
				if strings.HasPrefix(c.Text, directivePrefix) {
					l.errorf(c.Pos(), "lawful directives are not supported in _test.go files")
				}
			}
		}
	}
}

func splitDirective(c *ast.Comment) (verb, arg string) {
	verb, arg, _ = strings.Cut(strings.TrimPrefix(c.Text, directivePrefix), " ")
	return strings.TrimSpace(verb), strings.TrimSpace(arg)
}

// law records a law function under the interface that its parameter names, or
// on its own if it has function parameters instead.
func (l *loader) law(p *packages.Package, decl *ast.FuncDecl, c *ast.Comment) {
	if _, arg := splitDirective(c); arg != "" {
		l.errorf(c.Pos(), "%slaw takes no argument", directivePrefix)
		return
	}
	if decl.Recv != nil || decl.Body == nil {
		l.errorf(decl.Pos(), "a law must be a function with a body, not a method")
		return
	}
	sig := p.TypesInfo.Defs[decl.Name].Type().(*types.Signature)
	if sig.Results().Len() != 1 || !isBasic(sig.Results().At(0).Type(), types.Bool) {
		l.errorf(decl.Pos(), "law %s must return bool", decl.Name.Name)
		return
	}
	d := &lawDecl{pkg: p, decl: decl}
	var iface *types.Named
	onFuncs := false
	for _, field := range decl.Type.Params.List {
		onFuncs = onFuncs || isFunc(p.TypesInfo.TypeOf(field.Type))
		n, ok := types.Unalias(p.TypesInfo.TypeOf(field.Type)).(*types.Named)
		if !ok || !types.IsInterface(n) {
			continue
		}
		if iface != nil || len(field.Names) != 1 {
			l.errorf(field.Pos(), "law %s must have exactly one named interface parameter", decl.Name.Name)
			return
		}
		iface, d.iface, d.ifaceType = n, field.Names[0], field.Type
	}
	if onFuncs && iface != nil {
		l.errorf(decl.Pos(), "law %s cannot have both an interface parameter and function parameters", decl.Name.Name)
		return
	}
	if onFuncs {
		l.funcLaws[p.TypesInfo.Defs[decl.Name].(*types.Func)] = d
		return
	}
	if iface == nil {
		l.errorf(decl.Pos(), "law %s needs a parameter whose type is the interface it belongs to, or function parameters", decl.Name.Name)
		return
	}
	if iface.Obj().Pkg() != p.Types {
		l.errorf(decl.Pos(), "law %s must be in the package that declares %s, or users of that package would miss it", decl.Name.Name, iface.Obj().Name())
		return
	}
	for t := range iface.TypeArgs().Types() {
		tp, ok := types.Unalias(t).(*types.TypeParam)
		if !ok || slices.Contains(d.params, tp) {
			l.errorf(decl.Pos(), "law %s must use %s with its own distinct type parameters", decl.Name.Name, iface.Obj().Name())
			return
		}
		d.params = append(d.params, tp)
	}
	if sig.TypeParams().Len() != len(d.params) {
		l.errorf(decl.Pos(), "every type parameter of law %s must appear in %s", decl.Name.Name, iface.Obj().Name())
		return
	}
	l.laws[iface.Obj()] = append(l.laws[iface.Obj()], d)
}

// asserts reports whether an unmarked `var _ T = x` claims laws.
func (l *loader) asserts(d proofDecl) bool {
	t := d.pkg.TypesInfo.TypeOf(d.spec.Type)
	_, named := types.Unalias(t).(*types.Named)
	return named && len(l.lawful(t)) > 0
}

// claim reads a declaration that claims the laws of an interface for a type.
func (l *loader) claim(d proofDecl) *claim {
	spec, info := d.spec, d.pkg.TypesInfo
	if len(spec.Names) != 1 || spec.Names[0].Name != "_" || spec.Type == nil || len(spec.Values) != 1 {
		l.errorf(spec.Pos(), "%sproof needs the form: var _ Interface = Type{}", directivePrefix)
		return nil
	}
	iface, ok := types.Unalias(info.TypeOf(spec.Type)).(*types.Named)
	if !ok || !types.IsInterface(iface) {
		l.errorf(spec.Type.Pos(), "%sproof needs a named interface type", directivePrefix)
		return nil
	}
	impl := implementation(info.TypeOf(spec.Values[0]))
	if impl == nil {
		l.errorf(spec.Values[0].Pos(), "unsupported implementation %s: %s", info.TypeOf(spec.Values[0]), implementationRule)
		return nil
	}
	return &claim{proofDecl: d, iface: iface, impl: impl}
}

const implementationRule = "only non-generic named types, not pointers, are supported"

// implementation returns t as a type whose laws can be proved, or nil.
func implementation(t types.Type) *types.Named {
	n, ok := types.Unalias(t).(*types.Named)
	if !ok || types.IsInterface(n) || n.TypeArgs().Len() > 0 {
		return nil
	}
	return n
}

// target translates claims that share their proofs: one about functions, or
// any number about one type.
func (l *loader) target(g *group) *Target {
	d := g.claims[0]
	dir, ok := l.leanDir(d)
	if !ok {
		return nil
	}
	before := len(l.errs)
	t := &Target{Pos: l.fset.Position(d.at()), LeanDir: dir, Module: g.module, Dep: g.dep}
	methods := map[string]*Func{}
	if d.fn != nil {
		name := l.claimedLaws(t, d.proofDecl, methods)
		if len(l.errs) > before {
			return nil
		}
		if t.Module, ok = l.module(d, name); !ok {
			return nil
		}
	} else {
		t.Impl = d.impl.Obj().Name()
		t.Declared = slices.ContainsFunc(g.claims, func(c *claim) bool { return c.spec != nil })
		l.structures(t, g, methods)
	}
	if len(l.errs) > before {
		if !slices.ContainsFunc(g.claims, func(c *claim) bool { return c.root && c.declared() }) {
			// The reason may be far from the code that the user wrote.
			for _, err := range l.errs[before:] {
				if e, ok := err.(*Error); ok {
					e.Msg += fmt.Sprintf(" (%s needs laws at %s)", t.Impl, t.Pos)
				}
			}
		}
		return nil
	}
	if len(t.Laws) == 0 {
		l.errorf(d.at(), "%s has no laws", types.TypeString(d.iface, types.RelativeTo(d.pkg.Types)))
		return nil
	}
	for name := range methods {
		if reserved[name] {
			l.errorf(d.at(), "the name %s clashes with a word that Lean uses", name)
		}
	}
	names := map[string]token.Position{}
	for _, law := range t.Laws {
		if prev, dup := names[law.Name]; dup {
			hint := ""
			if len(g.claims) > 1 {
				hint = fmt.Sprintf("; to keep their proofs apart, declare one of the interfaces with %sproof Proofs.Name", directivePrefix)
			}
			l.errorf(d.at(), "two laws are named %s: %s and %s%s", law.Name, prev, law.Pos, hint)
		}
		if methods[law.Name] != nil {
			l.errorf(d.at(), "law %s has the same name as a method or function; rename the law", law.Name)
		}
		if reserved[law.Name] {
			l.errorf(d.at(), "law name %s clashes with a word that Lean uses; rename the law", law.Name)
		}
		names[law.Name] = law.Pos
	}
	for _, name := range sortedKeys(methods) {
		t.Methods = append(t.Methods, methods[name])
	}
	return t
}

// structures adds the interfaces that the claims of g are about, with their
// laws and the places that need them.
func (l *loader) structures(t *Target, g *group, methods map[string]*Func) {
	var all []*types.Named
	for _, c := range g.claims {
		for _, n := range interfaces(c.iface) {
			if !slices.ContainsFunc(all, func(m *types.Named) bool { return types.Identical(m, n) }) {
				all = append(all, n)
			}
		}
	}
	names := structureNames(all, g.claims[0].pkg.Types)
	laws := map[string][]*Law{}
	for _, n := range all {
		if len(l.laws[n.Origin().Obj()]) == 0 {
			continue
		}
		s := names[n.String()]
		before := len(t.Laws)
		l.collectLaws(t, g.claims[0].impl, n, methods)
		laws[s] = t.Laws[before:]
		needed := l.needed(g, n)
		for _, law := range laws[s] {
			law.Structure = s
			law.Needed = needed
		}
	}
	for _, n := range all {
		s := Structure{Name: names[n.String()]}
		for _, m := range l.lawful(n) {
			s.Laws = append(s.Laws, laws[names[m.String()]]...)
		}
		if len(s.Laws) > 0 {
			t.Structures = append(t.Structures, s)
		}
	}
}

// structureNames names interfaces by their full type. A name is as short as
// Group unless two of them share it.
func structureNames(all []*types.Named, pkg *types.Package) map[string]string {
	count := map[string]int{}
	for _, n := range all {
		count[n.Obj().Name()]++
	}
	names := map[string]string{}
	for _, n := range all {
		name := n.Obj().Name()
		if count[name] > 1 {
			name = types.TypeString(n, types.RelativeTo(pkg))
		}
		names[n.String()] = name
	}
	return names
}

// collectLaws adds the laws of iface itself, not of those it embeds.
func (l *loader) collectLaws(t *Target, impl, iface *types.Named, methods map[string]*Func) {
	for _, d := range l.laws[iface.Origin().Obj()] {
		bind := map[*types.TypeParam]types.Type{}
		for i, tp := range d.params {
			bind[tp] = iface.TypeArgs().At(i)
		}
		tr := &translator{loader: l, pkg: d.pkg, bind: bind, iface: d.pkg.TypesInfo.Defs[d.iface], where: "law " + d.decl.Name.Name, inside: []*lawDecl{d}}
		tr.method = func(name string, pos token.Pos) *Func {
			if f, ok := methods[name]; ok {
				return f
			}
			f := l.implMethod(t, impl, name)
			methods[name] = f
			return f
		}
		if f := tr.function(d.decl); f != nil {
			t.Laws = append(t.Laws, &Law{Func: *f, Pos: l.fset.Position(d.decl.Pos())})
		}
	}
}

func (l *loader) implMethod(t *Target, impl *types.Named, name string) *Func {
	obj, index, _ := types.LookupFieldOrMethod(impl, false, impl.Obj().Pkg(), name)
	fn, ok := obj.(*types.Func)
	if !ok || len(index) != 1 {
		l.errorf(impl.Obj().Pos(), "%s.%s must be declared directly on %s, not promoted from an embedded field", t.Impl, name, t.Impl)
		return nil
	}
	p := l.pkgs[fn.Pkg().Path()]
	for _, f := range p.Syntax {
		for _, decl := range f.Decls {
			if decl, ok := decl.(*ast.FuncDecl); ok && p.TypesInfo.Defs[decl.Name] == fn {
				tr := &translator{loader: l, pkg: p, where: t.Impl + "." + name}
				f := tr.function(decl)
				if f != nil {
					f.Go = tr.where
				}
				return f
			}
		}
	}
	l.errorf(impl.Obj().Pos(), "cannot find the source of %s.%s", t.Impl, name)
	return nil
}

func isFunc(t types.Type) bool {
	_, ok := t.Underlying().(*types.Signature)
	return ok
}

func isBasic(t types.Type, kinds ...types.BasicKind) bool {
	b, ok := types.Unalias(t).(*types.Basic)
	return ok && slices.Contains(kinds, b.Kind())
}
