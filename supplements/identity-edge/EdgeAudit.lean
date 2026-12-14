import Lean
import EdgeFinal

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`EdgeBasic, `EdgePass, `EdgeCycle, `EdgeSolo, `EdgeExact, `EdgeBind, `EdgeBridge, `EdgeExpand, `EdgeList, `EdgeObserve, `EdgeLower, `EdgeEnv, `EdgeFundamental, `EdgeCriterion, `EdgeLength, `EdgeIntro, `EdgeFinal] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.IdentityEdge.atK
#print axioms FrontierResearch.IdentityEdge.disjoint
#print axioms FrontierResearch.IdentityEdge.apart
#print axioms FrontierResearch.IdentityEdge.atSort
#print axioms FrontierResearch.IdentityEdge.stableNF
#print axioms FrontierResearch.IdentityEdge.smallK
#print axioms FrontierResearch.IdentityEdge.monomorphic
#print axioms FrontierResearch.IdentityEdge.varLower
#print axioms FrontierResearch.IdentityEdge.consume
#print axioms FrontierResearch.IdentityEdge.passes
#print axioms FrontierResearch.IdentityEdge.narrow
#print axioms FrontierResearch.IdentityEdge.accept
#print axioms FrontierResearch.IdentityEdge.first
#print axioms FrontierResearch.IdentityEdge.upperI
#print axioms FrontierResearch.IdentityEdge.triple
#print axioms FrontierResearch.IdentityEdge.run
#print axioms FrontierResearch.IdentityEdge.last
#print axioms FrontierResearch.IdentityEdge.self
#print axioms FrontierResearch.IdentityEdge.back
#print axioms FrontierResearch.IdentityEdge.refute
#print axioms FrontierResearch.IdentityEdge.repeatIdentity
#print axioms FrontierResearch.IdentityEdge.alone
#print axioms FrontierResearch.IdentityEdge.forward
#print axioms FrontierResearch.IdentityEdge.safeK
#print axioms FrontierResearch.IdentityEdge.exactTest
#print axioms FrontierResearch.IdentityEdge.exactFailure
#print axioms FrontierResearch.IdentityEdge.moveType
#print axioms FrontierResearch.IdentityEdge.arrow
#print axioms FrontierResearch.IdentityEdge.arrowHandles
#print axioms FrontierResearch.IdentityEdge.arrowUpper
#print axioms FrontierResearch.IdentityEdge.weaken
#print axioms FrontierResearch.IdentityEdge.convertLow
#print axioms FrontierResearch.IdentityEdge.bindHandles
#print axioms FrontierResearch.IdentityEdge.combine
#print axioms FrontierResearch.IdentityEdge.bindUpper
#print axioms FrontierResearch.IdentityEdge.three
#print axioms FrontierResearch.IdentityEdge.expose
#print axioms FrontierResearch.IdentityEdge.bridgeUpper
#print axioms FrontierResearch.IdentityEdge.eliminate
#print axioms FrontierResearch.IdentityEdge.acceptsOfNoSelf
#print axioms FrontierResearch.IdentityEdge.cast
#print axioms FrontierResearch.IdentityEdge.sameContext
#print axioms FrontierResearch.IdentityEdge.Above.atSort
#print axioms FrontierResearch.IdentityEdge.Above.target
#print axioms FrontierResearch.IdentityEdge.expandPlus
#print axioms FrontierResearch.IdentityEdge.expandSort
#print axioms FrontierResearch.IdentityEdge.shiftTwice
#print axioms FrontierResearch.IdentityEdge.feedRen
#print axioms FrontierResearch.IdentityEdge.literal
#print axioms FrontierResearch.IdentityEdge.Path.move
#print axioms FrontierResearch.IdentityEdge.argument
#print axioms FrontierResearch.IdentityEdge.see
#print axioms FrontierResearch.IdentityEdge.watchUpper
#print axioms FrontierResearch.IdentityEdge.read
#print axioms FrontierResearch.IdentityEdge.project
#print axioms FrontierResearch.IdentityEdge.allLists
#print axioms FrontierResearch.IdentityEdge.promote
#print axioms FrontierResearch.IdentityEdge.Args.ordinary
#print axioms FrontierResearch.IdentityEdge.Args.move
#print axioms FrontierResearch.IdentityEdge.Args.tail
#print axioms FrontierResearch.IdentityEdge.Args.up
#print axioms FrontierResearch.IdentityEdge.plugged
#print axioms FrontierResearch.IdentityEdge.Args.add
#print axioms FrontierResearch.IdentityEdge.Ready.safe
#print axioms FrontierResearch.IdentityEdge.Ready.sorted
#print axioms FrontierResearch.IdentityEdge.Ready.good
#print axioms FrontierResearch.IdentityEdge.readyPi
#print axioms FrontierResearch.IdentityEdge.readyLam
#print axioms FrontierResearch.IdentityEdge.readyApp
#print axioms FrontierResearch.IdentityEdge.fundamental
#print axioms FrontierResearch.IdentityEdge.original
#print axioms FrontierResearch.IdentityEdge.sufficient
#print axioms FrontierResearch.IdentityEdge.promotion
#print axioms FrontierResearch.IdentityEdge.criterion
#print axioms FrontierResearch.IdentityEdge.graph
#print axioms FrontierResearch.IdentityEdge.gap
#print axioms FrontierResearch.IdentityEdge.failure
#print axioms FrontierResearch.IdentityEdge.short
#print axioms FrontierResearch.IdentityEdge.minimum
#print axioms FrontierResearch.IdentityEdge.threeIff
#print axioms FrontierResearch.IdentityEdge.introOfBad
#print axioms FrontierResearch.IdentityEdge.badOfIntro
#print axioms FrontierResearch.IdentityEdge.typed
#print axioms FrontierResearch.IdentityEdge.separation
#print axioms FrontierResearch.IdentityEdge.pattern
#print axioms FrontierResearch.IdentityEdge.result
#print axioms FrontierResearch.IdentityEdge.fixed
#print axioms FrontierResearch.IdentityEdge.universal
#print axioms FrontierResearch.IdentityEdge.single
