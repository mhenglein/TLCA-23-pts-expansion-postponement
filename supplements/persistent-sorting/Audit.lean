import Lean
import PersistentSorting

open Lean FrontierResearch.PersistentSorting

#eval show CoreM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `PersistentSorting | throwError "module missing"
  let names := env.header.moduleData[idx.toNat]!.constNames
  if names.isEmpty then throwError "no declarations to audit"
  for n in names do
    for a in ← collectAxioms n do
      unless [`propext, `Quot.sound, `Classical.choice].contains a do
        throwError "{n} depends on unexpected axiom {a}"
  IO.println s!"Audited all {names.size} declarations in PersistentSorting"

#print axioms Seed.certificate
#print axioms atProduct
#print axioms universalGone
#print axioms singleGone
#print axioms SingleStep.pointwise
#print axioms SingleStep.criterion
#print axioms SingleStep.gone
#print axioms SingleStep.success
#print axioms SingleStep.excluded
