import Lean
import PacketControl

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`Packet, `PacketLoop, `PacketVisits, `PacketOpen, `PacketTypes, `PacketControl] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.Packet.reifyTyped
#print axioms FrontierResearch.Packet.reify
#print axioms FrontierResearch.Packet.Separate.inj
#print axioms FrontierResearch.Packet.symbolic
#print axioms FrontierResearch.Packet.impossible
#print axioms FrontierResearch.Packet.Family.stream
#print axioms FrontierResearch.Packet.Family.offset
#print axioms FrontierResearch.Packet.Family.uniqueMatch
#print axioms FrontierResearch.Packet.Family.finiteMatches
#print axioms FrontierResearch.Packet.Visits.follow
#print axioms FrontierResearch.Packet.Visits.opening
#print axioms FrontierResearch.Packet.Visits.bound
#print axioms FrontierResearch.Packet.Visits.noFiniteList
#print axioms FrontierResearch.Packet.Family.noFiniteObservers
#print axioms FrontierResearch.Packet.Family.noQ036
#print axioms FrontierResearch.Packet.visible
#print axioms FrontierResearch.Packet.reflectLoss
#print axioms FrontierResearch.Packet.closure
#print axioms FrontierResearch.Packet.readBox
#print axioms FrontierResearch.Packet.openFailure
#print axioms FrontierResearch.Packet.Family.runStream
#print axioms FrontierResearch.Packet.Family.generic
#print axioms FrontierResearch.Packet.Family.typed
#print axioms FrontierResearch.Packet.Family.stageEq
#print axioms FrontierResearch.Packet.Family.exactStages
#print axioms FrontierResearch.Packet.Family.failure
#print axioms FrontierResearch.Packet.Control.upper
#print axioms FrontierResearch.Packet.Control.lower
#print axioms FrontierResearch.Packet.Control.clash
#print axioms FrontierResearch.Packet.Control.lazyFails
#print axioms FrontierResearch.Packet.Control.strictResult
#print axioms FrontierResearch.Packet.Control.excluded
#print axioms FrontierResearch.Packet.Control.concrete
#print axioms FrontierResearch.Packet.Control.strictNoSort
#print axioms FrontierResearch.Packet.Control.strictDiverges
#print axioms FrontierResearch.Packet.Control.everyReduct
