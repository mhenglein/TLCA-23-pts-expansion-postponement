import Lean
import CofinalSortExample
import CofinalSortOrder

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`CofinalSort, `CofinalSortExample, `CofinalSortTest, `CofinalSortOrder] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.CofinalSort.Gap.red
#print axioms FrontierResearch.CofinalSort.Gap.head
#print axioms FrontierResearch.CofinalSort.back
#print axioms FrontierResearch.CofinalSort.forward
#print axioms FrontierResearch.CofinalSort.left
#print axioms FrontierResearch.CofinalSort.right
#print axioms FrontierResearch.CofinalSort.Gap.move
#print axioms FrontierResearch.CofinalSort.Gap.mark
#print axioms FrontierResearch.CofinalSort.Gap.liftWalk
#print axioms FrontierResearch.CofinalSort.Move.gap
#print axioms FrontierResearch.CofinalSort.Gap.force
#print axioms FrontierResearch.CofinalSort.Gap.walk
#print axioms FrontierResearch.CofinalSort.Mark.possible
#print axioms FrontierResearch.CofinalSort.Walk.possible
#print axioms FrontierResearch.CofinalSort.Walk.bound
#print axioms FrontierResearch.CofinalSort.Ranking.exact
#print axioms FrontierResearch.CofinalSort.Ranking.noConflict
#print axioms FrontierResearch.CofinalSort.Ranking.cases
#print axioms FrontierResearch.CofinalSort.Example.noConflict
#print axioms FrontierResearch.CofinalSort.Example.ab
#print axioms FrontierResearch.CofinalSort.Example.unstable
#print axioms FrontierResearch.CofinalSort.Example.incompatible
#print axioms FrontierResearch.CofinalSort.Example.loop
#print axioms FrontierResearch.CofinalSort.Example.possible
#print axioms FrontierResearch.CofinalSort.Example.inhabited
#print axioms FrontierResearch.CofinalSort.repair
#print axioms FrontierResearch.CofinalSort.test
#print axioms FrontierResearch.CofinalSort.persist
#print axioms FrontierResearch.CofinalSort.testIff
#print axioms FrontierResearch.CofinalSort.persistentIff
#print axioms FrontierResearch.CofinalSort.pullRed
#print axioms FrontierResearch.CofinalSort.recover
#print axioms FrontierResearch.CofinalSort.lostIff
#print axioms FrontierResearch.CofinalSort.Reaches.before
#print axioms FrontierResearch.CofinalSort.Round.follow
#print axioms FrontierResearch.CofinalSort.roundIff
#print axioms FrontierResearch.CofinalSort.failure
#print axioms FrontierResearch.CofinalSort.Lost.red
#print axioms FrontierResearch.CofinalSort.Lost.weaken
#print axioms FrontierResearch.CofinalSort.Lost.exclude
#print axioms FrontierResearch.CofinalSort.gone
#print axioms FrontierResearch.CofinalSort.arrowNormal
#print axioms FrontierResearch.CofinalSort.arrowDivergent
#print axioms FrontierResearch.CofinalSort.devArrow
#print axioms FrontierResearch.CofinalSort.noFunction
#print axioms FrontierResearch.CofinalSort.First.one
#print axioms FrontierResearch.CofinalSort.First.project
#print axioms FrontierResearch.CofinalSort.Firsts.red
#print axioms FrontierResearch.CofinalSort.Firsts.trans
#print axioms FrontierResearch.CofinalSort.order
#print axioms FrontierResearch.CofinalSort.boundary
#print axioms FrontierResearch.CofinalSort.split
#print axioms FrontierResearch.CofinalSort.infiniteGone
#print axioms FrontierResearch.CofinalSort.remaining
#print axioms FrontierResearch.CofinalSort.NormalLoss.single
#print axioms FrontierResearch.CofinalSort.sharp
