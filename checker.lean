/-
Checks finished proofs without running any code or syntax from the proof files.

Arguments: the module with the generated definitions, the module with the
proofs, then pairs of a statement and its proof. One line is printed per pair:
`ok`, `absent`, or `bad` and a reason.
-/
import Lean.CoreM
import Lean.Util.FoldConsts

open Lean

/-- The axioms of Lean's standard logic. Anything else is refused. -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

partial def axioms (env : Environment) (todo : List Name) (seen : NameSet) (found : Array Name) :
    Array Name :=
  match todo with
  | [] => found
  | n :: rest =>
    if seen.contains n then axioms env rest seen found
    else
      let seen := seen.insert n
      match env.find? n with
      | none => axioms env rest seen (found.push n)
      | some ci =>
        let found := if ci matches .axiomInfo _ then found.push n else found
        axioms env (ci.getUsedConstantsAsSet.toList ++ rest) seen found

def verdict (env : Environment) (statement proof : Name) : IO String := do
  if (env.find? proof).isNone then return "absent"
  let decl := Declaration.thmDecl {
    name := `_lawful, levelParams := [], type := mkConst statement, value := mkConst proof }
  match env.toKernelEnv.addDeclCore 0 0 decl none with
  | .error _ => return s!"bad {proof} does not prove {statement}"
  | .ok _ =>
    let bad := (axioms env [proof] {} #[]).filter (!allowed.contains ·)
    if bad.isEmpty then return "ok"
    if bad.contains ``sorryAx then return s!"bad {proof} uses sorry"
    return s!"bad {proof} depends on axioms that are not allowed: {bad.toList}"

partial def run (env : Environment) : List String → IO Unit
  | statement :: proof :: rest => do
    IO.println (← verdict env statement.toName proof.toName)
    run env rest
  | _ => pure ()

def main (args : List String) : IO Unit := do
  let gen :: proofs :: rest := args | throw (.userError "usage: GEN PROOFS (STATEMENT PROOF)...")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := gen.toName }, { module := proofs.toName }] {}
  run env rest
