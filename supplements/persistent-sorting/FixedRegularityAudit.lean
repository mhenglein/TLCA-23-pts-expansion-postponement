import Lean
import FixedRegularityControl

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`FixedRegularity, `FixedRegularityFixed, `FixedRegularityControl] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.FixedRegularity.square
#print axioms FrontierResearch.FixedRegularity.developed
#print axioms FrontierResearch.FixedRegularity.backward
#print axioms FrontierResearch.FixedRegularity.Site.underBinder
#print axioms FrontierResearch.FixedRegularity.Site.typed
#print axioms FrontierResearch.FixedRegularity.Site.ordinary
#print axioms FrontierResearch.FixedRegularity.Site.unique
#print axioms FrontierResearch.FixedRegularity.Site.bodyIff
#print axioms FrontierResearch.FixedRegularity.Site.outputIff
#print axioms FrontierResearch.FixedRegularity.Site.meetIff
#print axioms FrontierResearch.FixedRegularity.universal
#print axioms FrontierResearch.FixedRegularity.single
#print axioms FrontierResearch.FixedRegularity.fixedUniversal
#print axioms FrontierResearch.FixedRegularity.fixedSingle
#print axioms FrontierResearch.FixedRegularity.onlyUniversal
#print axioms FrontierResearch.FixedRegularity.onlySingle
#print axioms FrontierResearch.FixedRegularity.missingUniversal
#print axioms FrontierResearch.FixedRegularity.missingSingle
#print axioms FrontierResearch.FixedRegularity.Input.simpleCall
#print axioms FrontierResearch.FixedRegularity.lowerBound
#print axioms FrontierResearch.FixedRegularity.sharp
#print axioms FrontierResearch.FixedRegularity.Site.repeatIff
#print axioms FrontierResearch.FixedRegularity.control
#print axioms FrontierResearch.FixedRegularity.strictUniversal
#print axioms FrontierResearch.FixedRegularity.strictSingle
