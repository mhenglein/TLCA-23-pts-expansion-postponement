import Lean
import MarkerCorners

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`MarkerSystem, `MarkerCall, `MarkerRead, `MarkerExact, `MarkerCriterion, `MarkerShell, `MarkerOne, `MarkerCorners] do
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
#print axioms FrontierResearch.SortMarker.shellStep
#print axioms FrontierResearch.SortMarker.shellNormal
#print axioms FrontierResearch.SortMarker.normalAnnotation
#print axioms FrontierResearch.SortMarker.argM
#print axioms FrontierResearch.SortMarker.argB
#print axioms FrontierResearch.SortMarker.argSelf
#print axioms FrontierResearch.SortMarker.high
#print axioms FrontierResearch.SortMarker.run
#print axioms FrontierResearch.SortMarker.early
#print axioms FrontierResearch.SortMarker.late
#print axioms FrontierResearch.SortMarker.request
#print axioms FrontierResearch.SortMarker.readShell
#print axioms FrontierResearch.SortMarker.terminal
#print axioms FrontierResearch.SortMarker.probeSort
#print axioms FrontierResearch.SortMarker.original
#print axioms FrontierResearch.SortMarker.iffProbe
#print axioms FrontierResearch.SortMarker.exactShell
#print axioms FrontierResearch.SortMarker.testOfOne
#print axioms FrontierResearch.SortMarker.oneCriterion
#print axioms FrontierResearch.SortMarker.both
#print axioms FrontierResearch.SortMarker.raiseStep
#print axioms FrontierResearch.SortMarker.annSteps
#print axioms FrontierResearch.SortMarker.annContract
#print axioms FrontierResearch.SortMarker.testOfCorners
#print axioms FrontierResearch.SortMarker.cornerCriterion
