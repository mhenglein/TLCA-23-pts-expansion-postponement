import Lean
import LoopBody

open Lean FrontierResearch.LoopCofinal.Body

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`PersistentSorting, `LoopCofinal, `LoopSorts, `LoopBody] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"


#print axioms Cell.typed
#print axioms Cell.next
#print axioms Cell.cover
#print axioms recovery
#print axioms necessary
#print axioms typed
#print axioms identityCase
#print axioms erases
#print axioms nested
#print axioms transferLoop
