import Lean
import JointCriterion

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`JointTransfer, `JointCompare, `JointBoundary, `JointLambda, `JointCriterion] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.JointChecks.transferOfSwitch
#print axioms FrontierResearch.JointChecks.noLossOfLists
#print axioms FrontierResearch.JointChecks.changed
#print axioms FrontierResearch.JointChecks.cycleWithoutLoss
#print axioms FrontierResearch.JointChecks.fixedDouble
#print axioms FrontierResearch.JointChecks.literal
#print axioms FrontierResearch.JointChecks.originalTag
#print axioms FrontierResearch.JointChecks.compareIff
#print axioms FrontierResearch.JointChecks.inferIff
#print axioms FrontierResearch.JointChecks.originalProduct
#print axioms FrontierResearch.JointChecks.ordinaryInner
#print axioms FrontierResearch.JointChecks.atLambda
#print axioms FrontierResearch.JointChecks.tight
#print axioms FrontierResearch.JointChecks.actual
#print axioms FrontierResearch.JointChecks.incompatible
#print axioms FrontierResearch.JointChecks.first
#print axioms FrontierResearch.JointChecks.second
#print axioms FrontierResearch.JointChecks.through
#print axioms FrontierResearch.JointChecks.peel
#print axioms FrontierResearch.JointChecks.below
#print axioms FrontierResearch.JointChecks.cut
#print axioms FrontierResearch.JointChecks.unchanged
#print axioms FrontierResearch.JointChecks.relaxed
#print axioms FrontierResearch.JointChecks.sortedFirst
#print axioms FrontierResearch.JointChecks.sortedSecond
#print axioms FrontierResearch.JointChecks.specialize
#print axioms FrontierResearch.JointChecks.reduceSquare
#print axioms FrontierResearch.JointChecks.binders
#print axioms FrontierResearch.JointChecks.square
#print axioms FrontierResearch.JointChecks.boundary
