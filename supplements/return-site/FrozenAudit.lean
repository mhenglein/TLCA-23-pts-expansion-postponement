import Lean
import FrozenFinal

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`FrozenChallenge, `FrozenCod, `FrozenSupply, `FrozenArrow, `FrozenSwitch, `FrozenMark, `FrozenProject, `FrozenEnv, `FrozenCarry, `FrozenChain, `FrozenLocal, `FrozenRepeat, `FrozenPack, `FrozenStart, `FrozenCase, `FrozenActual, `FrozenFinal] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms FrontierResearch.Frozen.Shift.up
#print axioms FrontierResearch.Frozen.Fits.move
#print axioms FrontierResearch.Frozen.Fits.cut
#print axioms FrontierResearch.Frozen.Fits.test
#print axioms FrontierResearch.Frozen.Fits.feed
#print axioms FrontierResearch.Frozen.Fits.same
#print axioms FrontierResearch.Frozen.Fits.wk
#print axioms FrontierResearch.Frozen.Shift.one
#print axioms FrontierResearch.Frozen.Fits.lower
#print axioms FrontierResearch.Frozen.Fits.cod
#print axioms FrontierResearch.Frozen.Answer.finish
#print axioms FrontierResearch.Frozen.Answer.sort
#print axioms FrontierResearch.Frozen.Answer.app
#print axioms FrontierResearch.Frozen.SupplyMap.tail
#print axioms FrontierResearch.Frozen.SupplyMap.up
#print axioms FrontierResearch.Frozen.supply
#print axioms FrontierResearch.Frozen.replace
#print axioms FrontierResearch.Frozen.oldMove
#print axioms FrontierResearch.Frozen.oldType
#print axioms FrontierResearch.Frozen.arrow
#print axioms FrontierResearch.Frozen.identity
#print axioms FrontierResearch.Frozen.answered
#print axioms FrontierResearch.Frozen.Fits.trans
#print axioms FrontierResearch.Frozen.refute
#print axioms FrontierResearch.Frozen.switch
#print axioms FrontierResearch.Frozen.lost
#print axioms FrontierResearch.Frozen.interior
#print axioms FrontierResearch.Frozen.excludesReturn
#print axioms FrontierResearch.Frozen.Shift.comp
#print axioms FrontierResearch.Frozen.Shift.lower
#print axioms FrontierResearch.Frozen.From.start
#print axioms FrontierResearch.Frozen.From.move
#print axioms FrontierResearch.Frozen.From.change
#print axioms FrontierResearch.Frozen.From.red
#print axioms FrontierResearch.Frozen.Mark.id
#print axioms FrontierResearch.Frozen.Mark.par
#print axioms FrontierResearch.Frozen.Mark.red
#print axioms FrontierResearch.Frozen.Mark.move
#print axioms FrontierResearch.Frozen.Mark.change
#print axioms FrontierResearch.Frozen.Mark.wk
#print axioms FrontierResearch.Frozen.mark
#print axioms FrontierResearch.Frozen.PairMap.up
#print axioms FrontierResearch.Frozen.Mark.sub
#print axioms FrontierResearch.Frozen.Mark.inst
#print axioms FrontierResearch.Frozen.Mark.cross
#print axioms FrontierResearch.Frozen.Mark.project
#print axioms FrontierResearch.Frozen.Answer.cut
#print axioms FrontierResearch.Frozen.Reply.finish
#print axioms FrontierResearch.Frozen.Reply.sort
#print axioms FrontierResearch.Frozen.Reply.project
#print axioms FrontierResearch.Frozen.Reply.apply
#print axioms FrontierResearch.Frozen.Reply.beta
#print axioms FrontierResearch.Frozen.Env.sound
#print axioms FrontierResearch.Frozen.Env.older
#print axioms FrontierResearch.Frozen.Env.up
#print axioms FrontierResearch.Frozen.initial
#print axioms FrontierResearch.Frozen.applyCall
#print axioms FrontierResearch.Frozen.carry
#print axioms FrontierResearch.Frozen.preserve
#print axioms FrontierResearch.Frozen.keepSort
#print axioms FrontierResearch.Frozen.markFits
#print axioms FrontierResearch.Frozen.next
#print axioms FrontierResearch.Frozen.infinite
#print axioms FrontierResearch.Frozen.chain
#print axioms FrontierResearch.Frozen.kept
#print axioms FrontierResearch.Frozen.Shift.put
#print axioms FrontierResearch.Frozen.outside
#print axioms FrontierResearch.Frozen.reentry
#print axioms FrontierResearch.Frozen.noLocalAnswer
#print axioms FrontierResearch.Frozen.Witness.context
#print axioms FrontierResearch.Frozen.fromLocal
#print axioms FrontierResearch.Frozen.rebound
#print axioms FrontierResearch.Frozen.stationary
#print axioms FrontierResearch.Frozen.packed
#print axioms FrontierResearch.Frozen.packedSite
#print axioms FrontierResearch.Frozen.result
#print axioms FrontierResearch.Frozen.after
#print axioms FrontierResearch.Frozen.before
#print axioms FrontierResearch.Frozen.extendWitness
#print axioms FrontierResearch.Frozen.packUnique
#print axioms FrontierResearch.Frozen.packTerminal
#print axioms FrontierResearch.Frozen.alone
#print axioms FrontierResearch.Frozen.onlyFirst
#print axioms FrontierResearch.Frozen.enter
#print axioms FrontierResearch.Frozen.failed
#print axioms FrontierResearch.Frozen.build
#print axioms FrontierResearch.Frozen.rigidLoss
#print axioms FrontierResearch.Frozen.transfer
#print axioms FrontierResearch.Frozen.interiorTest
#print axioms FrontierResearch.Frozen.universal
#print axioms FrontierResearch.Frozen.star
