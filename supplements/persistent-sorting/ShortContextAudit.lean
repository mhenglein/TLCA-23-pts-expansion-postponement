import Lean
import ShortContextPack

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`FixedRegularity, `FixedRegularityFixed, `ShortContext, `ShortContextPack] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.ShortContext.stages
#print axioms FrontierResearch.ShortContext.replay
#print axioms FrontierResearch.ShortContext.replayCall
#print axioms FrontierResearch.ShortContext.restoreFive
#print axioms FrontierResearch.ShortContext.contracted
#print axioms FrontierResearch.ShortContext.recover
#print axioms FrontierResearch.ShortContext.compress
#print axioms FrontierResearch.ShortContext.close
#print axioms FrontierResearch.ShortContext.closedFailure
#print axioms FrontierResearch.ShortContext.oneUniversal
#print axioms FrontierResearch.ShortContext.oneSingle
#print axioms FrontierResearch.ShortContext.tripleUniversal
#print axioms FrontierResearch.ShortContext.tripleSingle
#print axioms FrontierResearch.ShortContext.principalUniversal
#print axioms FrontierResearch.ShortContext.principalSingle
#print axioms FrontierResearch.ShortContext.length
#print axioms FrontierResearch.ShortContext.lengthOneFailure
#print axioms FrontierResearch.ShortContext.arms
#print axioms FrontierResearch.ShortContext.forceProduct
#print axioms FrontierResearch.ShortContext.noProduct
#print axioms FrontierResearch.ShortContext.noMeet
#print axioms FrontierResearch.ShortContext.projectionUniversal
#print axioms FrontierResearch.ShortContext.projectionSingle
#print axioms FrontierResearch.ShortContext.siblingsUniversal
#print axioms FrontierResearch.ShortContext.siblingsSingle
#print axioms FrontierResearch.ShortContext.ordinaryUniversal
#print axioms FrontierResearch.ShortContext.ordinarySingle
#print axioms FrontierResearch.ShortContext.control
#print axioms FrontierResearch.ShortContext.Pack.fixed
#print axioms FrontierResearch.ShortContext.Pack.choices
#print axioms FrontierResearch.ShortContext.Pack.readBundle
#print axioms FrontierResearch.ShortContext.Pack.wellFormed
#print axioms FrontierResearch.ShortContext.Pack.assigned
#print axioms FrontierResearch.ShortContext.Pack.unique
#print axioms FrontierResearch.ShortContext.Pack.recover
#print axioms FrontierResearch.ShortContext.Pack.universal
#print axioms FrontierResearch.ShortContext.Pack.single
#print axioms FrontierResearch.ShortContext.Pack.restrictedUniversal
#print axioms FrontierResearch.ShortContext.Pack.restrictedSingle
#print axioms FrontierResearch.ShortContext.Pack.control
#print axioms FrontierResearch.ShortContext.Pack.noClosedApp
#print axioms FrontierResearch.ShortContext.Pack.atLeastOne
