import Lean
import HeadFinal

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`FixedRegularity, `FixedRegularityFixed, `ShortContext, `NeutralReflect, `NeutralCover, `NeutralExtend, `NeutralSupply, `NeutralApplication, `NeutralLoss, `NeutralLoop, `NeutralBoundary, `NeutralFinal, `HeadCast, `HeadValue, `HeadBind, `HeadApply, `HeadProgram, `HeadTree, `HeadGenerate, `HeadFlatten, `HeadSubstitution, `HeadClosure, `HeadPredicate, `HeadLoss, `HeadControl, `HeadFinal] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.HeadDelivery.headBeta
#print axioms FrontierResearch.HeadDelivery.cast
#print axioms FrontierResearch.HeadDelivery.askSub
#print axioms FrontierResearch.HeadDelivery.askRen
#print axioms FrontierResearch.HeadDelivery.askRed
#print axioms FrontierResearch.HeadDelivery.askConv
#print axioms FrontierResearch.HeadDelivery.familySort
#print axioms FrontierResearch.HeadDelivery.contSort
#print axioms FrontierResearch.HeadDelivery.askSort
#print axioms FrontierResearch.HeadDelivery.giveType
#print axioms FrontierResearch.HeadDelivery.askNF
#print axioms FrontierResearch.HeadDelivery.giveNF
#print axioms FrontierResearch.HeadDelivery.giveDelivers
#print axioms FrontierResearch.HeadDelivery.bindNF
#print axioms FrontierResearch.HeadDelivery.askApply
#print axioms FrontierResearch.HeadDelivery.fresh
#print axioms FrontierResearch.HeadDelivery.bindType
#print axioms FrontierResearch.HeadDelivery.bindHead
#print axioms FrontierResearch.HeadDelivery.bindSub
#print axioms FrontierResearch.HeadDelivery.giveSub
#print axioms FrontierResearch.HeadDelivery.Delivers.before
#print axioms FrontierResearch.HeadDelivery.one
#print axioms FrontierResearch.HeadDelivery.rightSub
#print axioms FrontierResearch.HeadDelivery.rightNF
#print axioms FrontierResearch.HeadDelivery.rightType
#print axioms FrontierResearch.HeadDelivery.combineNF
#print axioms FrontierResearch.HeadDelivery.combineType
#print axioms FrontierResearch.HeadDelivery.combineHead
#print axioms FrontierResearch.HeadDelivery.Program.change
#print axioms FrontierResearch.HeadDelivery.Program.move
#print axioms FrontierResearch.HeadDelivery.leaf
#print axioms FrontierResearch.HeadDelivery.together
#print axioms FrontierResearch.HeadDelivery.merge
#print axioms FrontierResearch.HeadDelivery.application
#print axioms FrontierResearch.HeadDelivery.tree
#print axioms FrontierResearch.HeadDelivery.deliver
#print axioms FrontierResearch.HeadDelivery.Program.generate
#print axioms FrontierResearch.HeadDelivery.treeGenerated
#print axioms FrontierResearch.HeadDelivery.giveRed
#print axioms FrontierResearch.HeadDelivery.straight
#print axioms FrontierResearch.HeadDelivery.straightHead
#print axioms FrontierResearch.HeadDelivery.flatten
#print axioms FrontierResearch.HeadDelivery.Values.older
#print axioms FrontierResearch.HeadDelivery.Values.last
#print axioms FrontierResearch.HeadDelivery.deliverLast
#print axioms FrontierResearch.HeadDelivery.substitution
#print axioms FrontierResearch.HeadDelivery.ofTrees
#print axioms FrontierResearch.HeadDelivery.Closure.typed
#print axioms FrontierResearch.HeadDelivery.Closure.program
#print axioms FrontierResearch.HeadDelivery.ofTree
#print axioms FrontierResearch.HeadDelivery.Reaches.generated
#print axioms FrontierResearch.HeadDelivery.Reaches.ofWN
#print axioms FrontierResearch.HeadDelivery.Test.call
#print axioms FrontierResearch.HeadDelivery.wnormal
#print axioms FrontierResearch.HeadDelivery.firstProduct
#print axioms FrontierResearch.HeadDelivery.atCall
#print axioms FrontierResearch.HeadDelivery.succeeds
#print axioms FrontierResearch.HeadDelivery.callTest
#print axioms FrontierResearch.HeadDelivery.predicateTest
#print axioms FrontierResearch.HeadDelivery.restriction
#print axioms FrontierResearch.HeadDelivery.leafOrSurface
#print axioms FrontierResearch.HeadDelivery.persistent
#print axioms FrontierResearch.HeadDelivery.restore
#print axioms FrontierResearch.HeadDelivery.hardOrRepair
#print axioms FrontierResearch.HeadDelivery.suffix
#print axioms FrontierResearch.HeadDelivery.Hard.fixed
#print axioms FrontierResearch.HeadDelivery.Control.top
#print axioms FrontierResearch.HeadDelivery.Control.data
#print axioms FrontierResearch.HeadDelivery.Control.skeleton
#print axioms FrontierResearch.HeadDelivery.Control.skeletonNF
#print axioms FrontierResearch.HeadDelivery.Control.instanceOf
#print axioms FrontierResearch.HeadDelivery.Control.good
#print axioms FrontierResearch.HeadDelivery.Control.noWeak
#print axioms FrontierResearch.HeadDelivery.Control.noTree
#print axioms FrontierResearch.HeadDelivery.Control.strict
#print axioms FrontierResearch.HeadDelivery.exclude
#print axioms FrontierResearch.HeadDelivery.Program.axis
#print axioms FrontierResearch.HeadDelivery.excludeSort
#print axioms FrontierResearch.HeadDelivery.predicateExclusion
