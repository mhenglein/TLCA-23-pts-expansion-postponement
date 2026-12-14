import Lean
import WorldSingle

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`WorldContext, `WorldAppend, `WorldProduct, `WorldSingle] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.ClosedWorld.refl
#print axioms FrontierResearch.ClosedWorld.trans
#print axioms FrontierResearch.ClosedWorld.length
#print axioms FrontierResearch.ClosedWorld.narrow
#print axioms FrontierResearch.ClosedWorld.back
#print axioms FrontierResearch.ClosedWorld.empty
#print axioms FrontierResearch.ClosedWorld.World.down
#print axioms FrontierResearch.ClosedWorld.World.repair
#print axioms FrontierResearch.ClosedWorld.shrink
#print axioms FrontierResearch.ClosedWorld.Map.self
#print axioms FrontierResearch.ClosedWorld.Map.thenMap
#print axioms FrontierResearch.ClosedWorld.weaken
#print axioms FrontierResearch.ClosedWorld.lookupAppend
#print axioms FrontierResearch.ClosedWorld.appendTyping
#print axioms FrontierResearch.ClosedWorld.validAppend
#print axioms FrontierResearch.ClosedWorld.split
#print axioms FrontierResearch.ClosedWorld.appendMoves
#print axioms FrontierResearch.ClosedWorld.World.append
#print axioms FrontierResearch.ClosedWorld.World.tail
#print axioms FrontierResearch.ClosedWorld.left
#print axioms FrontierResearch.ClosedWorld.right
#print axioms FrontierResearch.ClosedWorld.moveProd
#print axioms FrontierResearch.ClosedWorld.parts
#print axioms FrontierResearch.ClosedWorld.build
#print axioms FrontierResearch.ClosedWorld.body
#print axioms FrontierResearch.ClosedWorld.unpack
#print axioms FrontierResearch.ClosedWorld.descend
#print axioms FrontierResearch.ClosedWorld.fromAlive
#print axioms FrontierResearch.ClosedWorld.restoreProd
#print axioms FrontierResearch.ClosedWorld.worldIff
#print axioms FrontierResearch.ClosedWorld.extendIff
#print axioms FrontierResearch.ClosedWorld.singleIff
#print axioms FrontierResearch.ClosedWorld.handlesOfEP
#print axioms FrontierResearch.ClosedWorld.aliveOfHandles
#print axioms FrontierResearch.ClosedWorld.loss
#print axioms FrontierResearch.ClosedWorld.allWorlds
#print axioms FrontierResearch.ClosedWorld.one
#print axioms FrontierResearch.ClosedWorld.allIff
