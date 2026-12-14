import Lean
import LiftProduct

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`LiftCofinal, `LiftProduct] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.SortLift.Often.red
#print axioms FrontierResearch.SortLift.Often.up
#print axioms FrontierResearch.SortLift.Often.pick
#print axioms FrontierResearch.SortLift.Stays.red
#print axioms FrontierResearch.SortLift.Stays.up
#print axioms FrontierResearch.SortLift.stable
#print axioms FrontierResearch.SortLift.finiteInputs
#print axioms FrontierResearch.SortLift.assemble
#print axioms FrontierResearch.SortLift.decompose
#print axioms FrontierResearch.SortLift.product
