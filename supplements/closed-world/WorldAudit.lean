import Lean
import WorldWitness

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`WorldContext, `WorldAppend, `WorldProduct, `WorldSingle, `WorldSort, `WorldTests, `WorldBinder, `WorldSeal, `WorldCall, `WorldPath, `WorldObserve, `WorldPromotion, `WorldEnv, `WorldFundamental, `WorldCriterion, `WorldPoint, `WorldGraph, `WorldWitness] do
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
#print axioms FrontierResearch.ClosedWorld.Good.here
#print axioms FrontierResearch.ClosedWorld.Good.move
#print axioms FrontierResearch.ClosedWorld.Good.change
#print axioms FrontierResearch.ClosedWorld.Good.extend
#print axioms FrontierResearch.ClosedWorld.sortGood
#print axioms FrontierResearch.ClosedWorld.endSort
#print axioms FrontierResearch.ClosedWorld.End.change
#print axioms FrontierResearch.ClosedWorld.End.good
#print axioms FrontierResearch.ClosedWorld.arrowHandles
#print axioms FrontierResearch.ClosedWorld.Good.arrow
#print axioms FrontierResearch.ClosedWorld.Check.empty
#print axioms FrontierResearch.ClosedWorld.Check.change
#print axioms FrontierResearch.ClosedWorld.Safe.here
#print axioms FrontierResearch.ClosedWorld.Safe.move
#print axioms FrontierResearch.ClosedWorld.Safe.change
#print axioms FrontierResearch.ClosedWorld.disjoint
#print axioms FrontierResearch.ClosedWorld.atSort
#print axioms FrontierResearch.ClosedWorld.stableNF
#print axioms FrontierResearch.ClosedWorld.anti
#print axioms FrontierResearch.ClosedWorld.close
#print axioms FrontierResearch.ClosedWorld.openLow
#print axioms FrontierResearch.ClosedWorld.included
#print axioms FrontierResearch.ClosedWorld.Entry.move
#print axioms FrontierResearch.ClosedWorld.upperMove
#print axioms FrontierResearch.ClosedWorld.lowerMove
#print axioms FrontierResearch.ClosedWorld.convertLow
#print axioms FrontierResearch.ClosedWorld.stuck
#print axioms FrontierResearch.ClosedWorld.varResponse
#print axioms FrontierResearch.ClosedWorld.varLower
#print axioms FrontierResearch.ClosedWorld.fresh
#print axioms FrontierResearch.ClosedWorld.bindHandles
#print axioms FrontierResearch.ClosedWorld.bindUpper
#print axioms FrontierResearch.ClosedWorld.goodH
#print axioms FrontierResearch.ClosedWorld.atK
#print axioms FrontierResearch.ClosedWorld.liftAt
#print axioms FrontierResearch.ClosedWorld.plugInside
#print axioms FrontierResearch.ClosedWorld.specialize
#print axioms FrontierResearch.ClosedWorld.openSeal
#print axioms FrontierResearch.ClosedWorld.typeInside
#print axioms FrontierResearch.ClosedWorld.inner
#print axioms FrontierResearch.ClosedWorld.wrapUpper
#print axioms FrontierResearch.ClosedWorld.acceptsOfEP
#print axioms FrontierResearch.ClosedWorld.acceptsOpen
#print axioms FrontierResearch.ClosedWorld.arrowUpper
#print axioms FrontierResearch.ClosedWorld.three
#print axioms FrontierResearch.ClosedWorld.expose
#print axioms FrontierResearch.ClosedWorld.bridgeUpper
#print axioms FrontierResearch.ClosedWorld.eliminate
#print axioms FrontierResearch.ClosedWorld.shiftTwice
#print axioms FrontierResearch.ClosedWorld.feedRen
#print axioms FrontierResearch.ClosedWorld.literal
#print axioms FrontierResearch.ClosedWorld.Path.move
#print axioms FrontierResearch.ClosedWorld.argument
#print axioms FrontierResearch.ClosedWorld.see
#print axioms FrontierResearch.ClosedWorld.watchUpper
#print axioms FrontierResearch.ClosedWorld.read
#print axioms FrontierResearch.ClosedWorld.project
#print axioms FrontierResearch.ClosedWorld.allLists
#print axioms FrontierResearch.ClosedWorld.promote
#print axioms FrontierResearch.ClosedWorld.Args.ordinary
#print axioms FrontierResearch.ClosedWorld.Args.move
#print axioms FrontierResearch.ClosedWorld.Args.tail
#print axioms FrontierResearch.ClosedWorld.Args.up
#print axioms FrontierResearch.ClosedWorld.plugged
#print axioms FrontierResearch.ClosedWorld.Args.add
#print axioms FrontierResearch.ClosedWorld.Ready.safe
#print axioms FrontierResearch.ClosedWorld.Ready.sorted
#print axioms FrontierResearch.ClosedWorld.Ready.good
#print axioms FrontierResearch.ClosedWorld.readyPi
#print axioms FrontierResearch.ClosedWorld.readyLam
#print axioms FrontierResearch.ClosedWorld.readyApp
#print axioms FrontierResearch.ClosedWorld.fundamental
#print axioms FrontierResearch.ClosedWorld.start
#print axioms FrontierResearch.ClosedWorld.sufficient
#print axioms FrontierResearch.ClosedWorld.collapse
#print axioms FrontierResearch.ClosedWorld.pools
#print axioms FrontierResearch.ClosedWorld.criterion
#print axioms FrontierResearch.ClosedWorld.globalEP
#print axioms FrontierResearch.ClosedWorld.universal
#print axioms FrontierResearch.ClosedWorld.single
#print axioms FrontierResearch.ClosedWorld.apart
#print axioms FrontierResearch.ClosedWorld.monomorphic
#print axioms FrontierResearch.ClosedWorld.smallK
#print axioms FrontierResearch.ClosedWorld.consume
#print axioms FrontierResearch.ClosedWorld.passes
#print axioms FrontierResearch.ClosedWorld.restrictK
#print axioms FrontierResearch.ClosedWorld.accept
#print axioms FrontierResearch.ClosedWorld.refute
#print axioms FrontierResearch.ClosedWorld.between
#print axioms FrontierResearch.ClosedWorld.first
#print axioms FrontierResearch.ClosedWorld.upperI
#print axioms FrontierResearch.ClosedWorld.triple
#print axioms FrontierResearch.ClosedWorld.run
#print axioms FrontierResearch.ClosedWorld.last
#print axioms FrontierResearch.ClosedWorld.self
#print axioms FrontierResearch.ClosedWorld.failure
#print axioms FrontierResearch.ClosedWorld.graph
#print axioms FrontierResearch.ClosedWorld.globalGraph
#print axioms FrontierResearch.ClosedWorld.starGraph
#print axioms FrontierResearch.ClosedWorld.Alive.up
#print axioms FrontierResearch.ClosedWorld.Entry.down
#print axioms FrontierResearch.ClosedWorld.Bad.down
#print axioms FrontierResearch.ClosedWorld.exposeBad
#print axioms FrontierResearch.ClosedWorld.fromBad
#print axioms FrontierResearch.ClosedWorld.typed
#print axioms FrontierResearch.ClosedWorld.Witness.bad
#print axioms FrontierResearch.ClosedWorld.separation
#print axioms FrontierResearch.ClosedWorld.persist
