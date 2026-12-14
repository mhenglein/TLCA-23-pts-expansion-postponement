import Lean
import CaptureFinal

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  for mod in [`FixedRegularity, `FixedRegularityFixed, `ShortContext, `NeutralReflect, `NeutralCover, `NeutralExtend, `NeutralSupply, `NeutralApplication, `NeutralLoss, `NeutralLoop, `NeutralBoundary, `NeutralFinal, `HeadCast, `HeadValue, `HeadBind, `HeadApply, `HeadProgram, `HeadTree, `HeadGenerate, `HeadFlatten, `HeadSubstitution, `HeadClosure, `HeadPredicate, `HeadLoss, `HeadControl, `HeadFinal, `PersistentSorting, `CaptureRaw, `CaptureMark, `CaptureAvoid, `CaptureOpaque, `CaptureSeed, `CaptureWitness, `CaptureCompare, `CaptureLimit, `CaptureOpen, `CaptureStrict, `CaptureFrame, `CaptureTrim, `CaptureBarrier, `CaptureShell, `CapturePair, `CaptureFinal] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "no declarations to audit in {mod}"
    for n in names do
      for a in ← collectAxioms n do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "{n} depends on unexpected axiom {a}"
    IO.println s!"Audited all {names.size} declarations in {mod}"


#print axioms FrontierResearch.BinderCapture.Made.normal
#print axioms FrontierResearch.BinderCapture.Made.ren
#print axioms FrontierResearch.BinderCapture.Made.old
#print axioms FrontierResearch.BinderCapture.Made.sub
#print axioms FrontierResearch.BinderCapture.Made.plug
#print axioms FrontierResearch.BinderCapture.Made.parts
#print axioms FrontierResearch.BinderCapture.Made.lam
#print axioms FrontierResearch.BinderCapture.Made.pi
#print axioms FrontierResearch.BinderCapture.Made.step
#print axioms FrontierResearch.BinderCapture.Made.head
#print axioms FrontierResearch.BinderCapture.Made.follow
#print axioms FrontierResearch.BinderCapture.spine
#print axioms FrontierResearch.BinderCapture.generated
#print axioms FrontierResearch.BinderCapture.markNF
#print axioms FrontierResearch.BinderCapture.markSub
#print axioms FrontierResearch.BinderCapture.markRen
#print axioms FrontierResearch.BinderCapture.up
#print axioms FrontierResearch.BinderCapture.Guarded.sub
#print axioms FrontierResearch.BinderCapture.Guarded.ren
#print axioms FrontierResearch.BinderCapture.Tagged.ren
#print axioms FrontierResearch.BinderCapture.Tagged.sub
#print axioms FrontierResearch.BinderCapture.Guarded.red
#print axioms FrontierResearch.BinderCapture.Tagged.red
#print axioms FrontierResearch.BinderCapture.protect
#print axioms FrontierResearch.BinderCapture.Avoid.shift
#print axioms FrontierResearch.BinderCapture.visible
#print axioms FrontierResearch.BinderCapture.hidden
#print axioms FrontierResearch.BinderCapture.fresh
#print axioms FrontierResearch.BinderCapture.Apart.up
#print axioms FrontierResearch.BinderCapture.Avoid.lower
#print axioms FrontierResearch.BinderCapture.raised
#print axioms FrontierResearch.BinderCapture.Avoid.back
#print axioms FrontierResearch.BinderCapture.original
#print axioms FrontierResearch.BinderCapture.protectedBody
#print axioms FrontierResearch.BinderCapture.tagged
#print axioms FrontierResearch.BinderCapture.marked
#print axioms FrontierResearch.BinderCapture.top
#print axioms FrontierResearch.BinderCapture.certified
#print axioms FrontierResearch.BinderCapture.nonlam
#print axioms FrontierResearch.BinderCapture.noInhabitant
#print axioms FrontierResearch.BinderCapture.perpetual
#print axioms FrontierResearch.BinderCapture.testSort
#print axioms FrontierResearch.BinderCapture.typed
#print axioms FrontierResearch.BinderCapture.locked
#print axioms FrontierResearch.BinderCapture.persistent
#print axioms FrontierResearch.BinderCapture.outside
#print axioms FrontierResearch.BinderCapture.Outside.later
#print axioms FrontierResearch.BinderCapture.Outside.notGenerated
#print axioms FrontierResearch.BinderCapture.Outside.noForm
#print axioms FrontierResearch.BinderCapture.Outside.follow
#print axioms FrontierResearch.BinderCapture.Outside.function
#print axioms FrontierResearch.BinderCapture.data
#print axioms FrontierResearch.BinderCapture.notCall
#print axioms FrontierResearch.BinderCapture.notProbe
#print axioms FrontierResearch.BinderCapture.findType
#print axioms FrontierResearch.BinderCapture.bounded
#print axioms FrontierResearch.BinderCapture.closure
#print axioms FrontierResearch.BinderCapture.program
#print axioms FrontierResearch.BinderCapture.tree
#print axioms FrontierResearch.BinderCapture.Outside.surface
#print axioms FrontierResearch.BinderCapture.Outside.excluded
#print axioms FrontierResearch.BinderCapture.Outside.all
#print axioms FrontierResearch.BinderCapture.included
#print axioms FrontierResearch.BinderCapture.project
#print axioms FrontierResearch.BinderCapture.succeeds
#print axioms FrontierResearch.BinderCapture.test
#print axioms FrontierResearch.BinderCapture.openPath
#print axioms FrontierResearch.BinderCapture.openProbe
#print axioms FrontierResearch.BinderCapture.strict
#print axioms FrontierResearch.BinderCapture.reindexNF
#print axioms FrontierResearch.BinderCapture.productOutside
#print axioms FrontierResearch.BinderCapture.arrowSort
#print axioms FrontierResearch.BinderCapture.arrowIff
#print axioms FrontierResearch.BinderCapture.Trim.normal
#print axioms FrontierResearch.BinderCapture.Trim.bind
#print axioms FrontierResearch.BinderCapture.Trim.product
#print axioms FrontierResearch.BinderCapture.Trim.call
#print axioms FrontierResearch.BinderCapture.fixed
#print axioms FrontierResearch.BinderCapture.Keep.up
#print axioms FrontierResearch.BinderCapture.trim
#print axioms FrontierResearch.BinderCapture.replace
#print axioms FrontierResearch.BinderCapture.reindexTagged
#print axioms FrontierResearch.BinderCapture.coreType
#print axioms FrontierResearch.BinderCapture.coreDiverges
#print axioms FrontierResearch.BinderCapture.coreTagged
#print axioms FrontierResearch.BinderCapture.observeSort
#print axioms FrontierResearch.BinderCapture.observeSub
#print axioms FrontierResearch.BinderCapture.passiveArg
#print axioms FrontierResearch.BinderCapture.observeOutside
#print axioms FrontierResearch.BinderCapture.visibleArg
#print axioms FrontierResearch.BinderCapture.fixedArg
#print axioms FrontierResearch.BinderCapture.raw
#print axioms FrontierResearch.BinderCapture.extract
#print axioms FrontierResearch.BinderCapture.stable
#print axioms FrontierResearch.BinderCapture.leads
#print axioms FrontierResearch.BinderCapture.shellOutside
#print axioms FrontierResearch.BinderCapture.excludes
#print axioms FrontierResearch.BinderCapture.shape
#print axioms FrontierResearch.BinderCapture.coupledSort
#print axioms FrontierResearch.BinderCapture.keep
#print axioms FrontierResearch.BinderCapture.reveal
#print axioms FrontierResearch.BinderCapture.finish
#print axioms FrontierResearch.BinderCapture.observeRed
#print axioms FrontierResearch.BinderCapture.pair
#print axioms FrontierResearch.BinderCapture.hard
#print axioms FrontierResearch.BinderCapture.direct
#print axioms FrontierResearch.BinderCapture.impossibleCheck
#print axioms FrontierResearch.BinderCapture.positive
#print axioms FrontierResearch.BinderCapture.result
#print axioms FrontierResearch.BinderCapture.universal
#print axioms FrontierResearch.BinderCapture.single
