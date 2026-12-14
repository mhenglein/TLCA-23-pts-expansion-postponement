import Lean
import UnfoldStream

open Lean FrontierResearch.Unfold

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`LoopCofinal, `Unfold, `UnfoldSimple, `UnfoldStream] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"

#print axioms Layer.develop
#print axioms System.factor
#print axioms System.restore
#print axioms System.often
#print axioms System.handles
#print axioms System.lossAt
#print axioms System.failures
#print axioms oneHoleLoss
#print axioms hidden
#print axioms stationary
#print axioms Returns.recursive
#print axioms recursiveCofinal
#print axioms recursiveAt
#print axioms Stream.typed
#print axioms Stream.Stage.next
#print axioms Stream.openGood
#print axioms Stream.functions
#print axioms Stream.recovery
#print axioms Stream.arbitrary
#print axioms Stream.noNormal
#print axioms Stream.noFunctionNormal
