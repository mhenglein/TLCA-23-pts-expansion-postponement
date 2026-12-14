import Lean
import ReturnRoot

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`ReturnPack, `ReturnDemand, `ReturnIdentity, `ReturnMap, `ReturnOnly, `ReturnLift, `ReturnBridge, `ReturnEdge, `ReturnRoot] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.ReturnSite.storeSort
#print axioms FrontierResearch.ReturnSite.storeInst
#print axioms FrontierResearch.ReturnSite.readStore
#print axioms FrontierResearch.ReturnSite.storeLoss
#print axioms FrontierResearch.ReturnSite.demandSort
#print axioms FrontierResearch.ReturnSite.demandLoss
#print axioms FrontierResearch.ReturnSite.wrapperLoss
#print axioms FrontierResearch.ReturnSite.split
#print axioms FrontierResearch.ReturnSite.readSort
#print axioms FrontierResearch.ReturnSite.guardSort
#print axioms FrontierResearch.ReturnSite.idAt
#print axioms FrontierResearch.ReturnSite.guardLoss
#print axioms FrontierResearch.ReturnSite.guardSub
#print axioms FrontierResearch.ReturnSite.place
#print axioms FrontierResearch.ReturnSite.inputTyping
#print axioms FrontierResearch.ReturnSite.guardMap
#print axioms FrontierResearch.ReturnSite.blockedGuard
#print axioms FrontierResearch.ReturnSite.first
#print axioms FrontierResearch.ReturnSite.second
#print axioms FrontierResearch.ReturnSite.actual
#print axioms FrontierResearch.ReturnSite.principal
#print axioms FrontierResearch.ReturnSite.ordinary
#print axioms FrontierResearch.ReturnSite.substitution
#print axioms FrontierResearch.ReturnSite.returns
#print axioms FrontierResearch.ReturnSite.instanceCall
#print axioms FrontierResearch.ReturnSite.unanswered
#print axioms FrontierResearch.ReturnSite.repeatFailure
#print axioms FrontierResearch.ReturnSite.repeatSwitch
#print axioms FrontierResearch.ReturnSite.repeatEdge
#print axioms FrontierResearch.ReturnSite.unique
#print axioms FrontierResearch.ReturnSite.terminal
#print axioms FrontierResearch.ReturnSite.alternatives
#print axioms FrontierResearch.ReturnSite.forced
#print axioms FrontierResearch.ReturnSite.fixedStep
#print axioms FrontierResearch.ReturnSite.elevate
#print axioms FrontierResearch.ReturnSite.ofCall
#print axioms FrontierResearch.ReturnSite.ofInterior
#print axioms FrontierResearch.ReturnSite.dataBlock
#print axioms FrontierResearch.ReturnSite.blocks
#print axioms FrontierResearch.ReturnSite.noEP
#print axioms FrontierResearch.ReturnSite.universal
#print axioms FrontierResearch.ReturnSite.star
#print axioms FrontierResearch.ReturnSite.edge
#print axioms FrontierResearch.ReturnSite.rootLoop
#print axioms FrontierResearch.ReturnSite.rootFailure
#print axioms FrontierResearch.ReturnSite.rootUniversal
#print axioms FrontierResearch.ReturnSite.rootStar
