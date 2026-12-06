/-
Declaration index for a Lean package, read from the compiled environment rather than from
source text.

  lake env lean --run /path/to/DeclIndex.lean MODULE [MODULE ...]

Run from the root of the package whose modules are indexed (so that `lake env` supplies
its search path). Each MODULE is imported on its own, in a fresh environment: modules of
the upstream development reuse top-level names (`Th3`, `MC`, ...) and are not jointly
importable, and keeping them apart is also what keeps incompatible theories separate.

Prints one JSON object per module: every non-internal constant declared in that module,
with its kind, pretty-printed type, source range, and the axioms its value transitively
uses (`Lean.collectAxioms`, the same closure `#print axioms` reports).
-/
import Lean
open Lean Meta

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def indexModule (mod : Name) : IO Json := do
  let env ← importModules #[{ module := mod }] {} (trustLevel := 1024)
  let some modIdx := env.getModuleIdx? mod
    | throw <| IO.userError s!"module {mod} not found after import"
  let ctx : Core.Context := { fileName := "<DeclIndex>", fileMap := default, maxHeartbeats := 0 }
  let st : Core.State := { env }
  let act : MetaM Json := do
    let mut decls : Array Json := #[]
    for (name, ci) in env.constants.map₁.toList do
      unless env.getModuleIdxFor? name == some modIdx do continue
      if name.isInternalDetail then continue
      let axs ← collectAxioms name
      let axs := axs.toList.map toString |>.mergeSort (· ≤ ·)
      let fmt ← withOptions (fun o => o.setBool `pp.proofs false) <| ppExpr ci.type
      let range? ← findDeclarationRanges? name
      let pos := match range? with
        | some r => Json.mkObj [("line", r.range.pos.line), ("column", r.range.pos.column),
                                ("end_line", r.range.endPos.line)]
        | none => Json.null
      decls := decls.push <| Json.mkObj [
        ("name", toString name),
        ("kind", kindOf ci),
        ("type", (fmt.pretty 100000)),
        ("pos", pos),
        ("axioms", toJson axs),
        ("uses_sorry", toJson (axs.contains "sorryAx")),
        ("nonstandard_axioms", toJson (axs.filter fun a =>
            a != "sorryAx" && !(standardAxioms.map toString).contains a)) ]
    return Json.mkObj [("module", toString mod), ("declarations", Json.arr decls)]
  let (j, _) ← (act.run' {} {}).toIO ctx st
  return j

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: lake env lean --run DeclIndex.lean MODULE [MODULE ...]"
    return 2
  initSearchPath (← findSysroot)
  for m in args do
    let j ← indexModule m.toName
    IO.println j.compress
  return 0
