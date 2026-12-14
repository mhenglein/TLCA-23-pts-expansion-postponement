import Lean
import MarkerCriterion

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`MarkerSystem, `MarkerCall, `MarkerRead, `MarkerExact, `MarkerCriterion] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.SortMarker.keep
#print axioms FrontierResearch.SortMarker.reflect
#print axioms FrontierResearch.SortMarker.selfTag
#print axioms FrontierResearch.SortMarker.otherTag
#print axioms FrontierResearch.SortMarker.bTyped
#print axioms FrontierResearch.SortMarker.inside
#print axioms FrontierResearch.SortMarker.first
#print axioms FrontierResearch.SortMarker.stops
#print axioms FrontierResearch.SortMarker.returns
#print axioms FrontierResearch.SortMarker.converges
#print axioms FrontierResearch.SortMarker.supply
#print axioms FrontierResearch.SortMarker.wrap
#print axioms FrontierResearch.SortMarker.cheap
#print axioms FrontierResearch.SortMarker.innerB
#print axioms FrontierResearch.SortMarker.piB
#print axioms FrontierResearch.SortMarker.reach
#print axioms FrontierResearch.SortMarker.ordinary
#print axioms FrontierResearch.SortMarker.initial
#print axioms FrontierResearch.SortMarker.requested
#print axioms FrontierResearch.SortMarker.restore
#print axioms FrontierResearch.SortMarker.assigned
#print axioms FrontierResearch.SortMarker.bOnly
#print axioms FrontierResearch.SortMarker.rightB
#print axioms FrontierResearch.SortMarker.bodyB
#print axioms FrontierResearch.SortMarker.fromOnce
#print axioms FrontierResearch.SortMarker.narrow
#print axioms FrontierResearch.SortMarker.domainB
#print axioms FrontierResearch.SortMarker.onceAnswer
#print axioms FrontierResearch.SortMarker.twiceAnswer
#print axioms FrontierResearch.SortMarker.pointwise
#print axioms FrontierResearch.SortMarker.onceIff
#print axioms FrontierResearch.SortMarker.byEP
#print axioms FrontierResearch.SortMarker.twoOfSwitch
#print axioms FrontierResearch.SortMarker.testOfTwo
#print axioms FrontierResearch.SortMarker.restrict
#print axioms FrontierResearch.SortMarker.small
#print axioms FrontierResearch.SortMarker.criterion
#print axioms FrontierResearch.SortMarker.twoCriterion
#print axioms FrontierResearch.SortMarker.fixed
#print axioms FrontierResearch.SortMarker.universal
