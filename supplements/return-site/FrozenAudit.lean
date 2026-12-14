import Lean
import FrozenSwitch

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`FrozenChallenge, `FrozenCod, `FrozenSupply, `FrozenArrow, `FrozenSwitch] do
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
