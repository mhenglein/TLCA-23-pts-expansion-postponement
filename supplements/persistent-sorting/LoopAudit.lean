import Lean
import LoopSorts

open Lean FrontierResearch.LoopCofinal

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`LoopCofinal, `LoopSorts] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms shifts
#print axioms cleanC
#print axioms cleanH
#print axioms Stage.next
#print axioms Stage.cover
#print axioms cofinal
#print axioms seedCofinal
#print axioms Shape.retype
#print axioms recoverSort
