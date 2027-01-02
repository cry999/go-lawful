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
	directive *ast.Comment
	spec      *ast.ValueSpec // a claim about a type, or
	fn        *ast.FuncDecl  // a claim about functions
}

func (d proofDecl) Pos() token.Pos {
	if d.fn != nil {
		return d.fn.Pos()
	}
	return d.spec.Pos()
}

// Load finds every `//lawful:proof` in the packages that match patterns and
// translates it, its laws and its methods to the IR. It is an error if these
// packages rely on laws without a proof. Proofs in other packages that they
// rely on are loaded too.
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
	l := &loader{fset: fset, pkgs: map[string]*packages.Package{}, laws: map[*types.TypeName][]*lawDecl{}, funcLaws: map[*types.Func]*lawDecl{}}
	packages.Visit(roots, nil, func(p *packages.Package) {
		l.pkgs[p.PkgPath] = p
		for _, e := range p.Errors {
			l.errs = append(l.errs, e)
		}
	})
	if len(l.errs) > 0 {
		return nil, errors.Join(l.errs...)
	}

	var claims, funcClaims []*claim
	for _, path := range sortedKeys(l.pkgs) {
		p := l.pkgs[path]
		root := slices.Contains(roots, p)
		for _, d := range l.scan(p) {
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
				claims = append(claims, c)
			} else if !root { // a use of it fails for want of a proof
				l.errs = l.errs[:before]
			}
		}
		if root {
			l.rejectTestDirectives(p)
		}
	}
	// Prefer proofs that are checked anyway.
	slices.SortStableFunc(claims, func(a, b *claim) int {
		if a.root == b.root {
			return 0
		} else if a.root {
			return -1
		}
		return 1
	})
	for _, path := range sortedKeys(l.pkgs) {
		if p := l.pkgs[path]; slices.Contains(roots, p) {
			l.checkUses(p, claims)
		}
	}
	var targets []*Target
	seen := map[[2]string]token.Position{}
	for _, c := range slices.Concat(claims, funcClaims) {
		if !c.root && !c.used {
			continue
		}
		t := l.target(c)
		if t == nil {
			continue
		}
		key := [2]string{t.LeanDir, t.Module}
		if prev, dup := seen[key]; dup {
			l.errorf(c.Pos(), "%s is already used at %s; name the proof with %sproof Proofs.Name", t.Module, prev, directivePrefix)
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
// that is not attached to a declaration that can carry it.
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
					if c := take(doc, "proof"); c != nil {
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

// claim reads the declaration that a proof directive is attached to.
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
	impl, ok := types.Unalias(info.TypeOf(spec.Values[0])).(*types.Named)
	if !ok || types.IsInterface(impl) || impl.TypeArgs().Len() > 0 {
		l.errorf(spec.Values[0].Pos(), "unsupported implementation %s: only non-generic named types, not pointers, are supported", info.TypeOf(spec.Values[0]))
		return nil
	}
	return &claim{proofDecl: d, iface: iface, impl: impl}
}

func (l *loader) target(d *claim) *Target {
	if d.pkg.Module == nil || d.pkg.Module.Dir == "" {
		l.errorf(d.Pos(), "package %s is not in a module, or its module is vendored", d.pkg.PkgPath)
		return nil
	}
	before := len(l.errs)
	t := &Target{
		Pos:     l.fset.Position(d.Pos()),
		LeanDir: filepath.Join(d.pkg.Module.Dir, "lean"),
		Dep:     !d.root,
	}
	methods := map[string]*Func{}
	var name string // of the proofs, by default
	if d.fn != nil {
		name = l.claimedLaws(t, d.proofDecl, methods)
	} else {
		name = d.impl.Obj().Name()
		t.Impl = name
		t.Interface = types.TypeString(d.iface, types.RelativeTo(d.pkg.Types))
		names := l.structureNames(d)
		laws := map[string][]*Law{}
		for _, n := range l.lawful(d.iface) {
			s := names[n.String()]
			before := len(t.Laws)
			l.collectLaws(t, d.impl, n, methods)
			laws[s] = t.Laws[before:]
			for _, law := range laws[s] {
				law.Structure = s
			}
		}
		for _, n := range interfaces(d.iface) {
			s := Structure{Name: names[n.String()]}
			for _, m := range l.lawful(n) {
				s.Laws = append(s.Laws, laws[names[m.String()]]...)
			}
			if len(s.Laws) > 0 {
				t.Structures = append(t.Structures, s)
			}
		}
	}
	if len(l.errs) > before {
		return nil
	}
	if len(t.Laws) == 0 {
		l.errorf(d.Pos(), "%s has no laws", t.Interface)
		return nil
	}
	_, module := splitDirective(d.directive)
	if module == "" {
		module = "Proofs." + name
	}
	if !moduleRE.MatchString(module) {
		l.errorf(d.directive.Pos(), "bad proof name %q: want Proofs.Name, with each part starting with A-Z", module)
		return nil
	}
	t.Module = module
	for name := range methods {
		if reserved[name] {
			l.errorf(d.Pos(), "the name %s clashes with a word that Lean uses", name)
		}
	}
	names := map[string]token.Position{}
	for _, law := range t.Laws {
		if prev, dup := names[law.Name]; dup {
			l.errorf(d.Pos(), "two laws are named %s: %s and %s", law.Name, prev, law.Pos)
		}
		if methods[law.Name] != nil {
			l.errorf(d.Pos(), "law %s has the same name as a method or function; rename the law", law.Name)
		}
		if reserved[law.Name] {
			l.errorf(d.Pos(), "law name %s clashes with a word that Lean uses; rename the law", law.Name)
		}
		names[law.Name] = law.Pos
	}
	for _, name := range sortedKeys(methods) {
		t.Methods = append(t.Methods, methods[name])
	}
	return t
}

// structureNames names the interfaces that a claim is about, by their full
// type. A name is as short as Group unless two of them share it.
func (l *loader) structureNames(d *claim) map[string]string {
	all := interfaces(d.iface)
	count := map[string]int{}
	for _, n := range all {
		count[n.Obj().Name()]++
	}
	names := map[string]string{}
	for _, n := range all {
		name := n.Obj().Name()
		if count[name] > 1 {
			name = types.TypeString(n, types.RelativeTo(d.pkg.Types))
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
