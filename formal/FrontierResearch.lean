import FrontierResearch.Growth
import FrontierResearch.Layers
import FrontierResearch.Probe
import FrontierResearch.Erasure
import FrontierResearch.ManySorts
import FrontierResearch.MarkChecks
import FrontierResearch.Intrinsic
import FrontierResearch.LoopTest
import FrontierResearch.PairTest
import FrontierResearch.DescentTest
import FrontierResearch.DiagonalTest
import FrontierResearch.SlotTest
import FrontierResearch.FeedbackTest
import FrontierResearch.UniversalTest
import FrontierResearch.ConstantTest
import FrontierResearch.SortPathTest
import FrontierResearch.SortRepairTest
import FrontierResearch.HeadTest
import FrontierResearch.HeadCallTest
import FrontierResearch.ChangeTest
import FrontierResearch.NeutralTest
import FrontierResearch.ContextTest
import FrontierResearch.ColourTest
import FrontierResearch.ColourConflictTest
import FrontierResearch.DirectedTest
import FrontierResearch.SignedTest
import FrontierResearch.GapTest
import FrontierResearch.TwinTest
import FrontierResearch.CastHead
import FrontierResearch.DemandTest
import FrontierResearch.ComponentTest
import FrontierResearch.FreshTest
import FrontierResearch.FamilyTest
import FrontierResearch.WrapTest
import FrontierResearch.InertModel
import FrontierResearch.WrappedCalls
import FrontierResearch.PairWitness
import FrontierResearch.PairedSortTest
import FrontierResearch.PairedFit
import FrontierResearch.DomainTest
import FrontierResearch.CompatibleSubstitutions.Dependent
import FrontierResearch.CompatibleSubstitutions.NestedTest
import FrontierResearch.CompatibleSubstitutions.Tower
import FrontierResearch.ExtraArgument.Fixed.Position
import FrontierResearch.InertInput
import FrontierResearch.BlockedCalls.LossChain.Surface
import FrontierResearch.BlockedCalls.Product.Finite
import FrontierResearch.CompatibleSubstitutions.Controls
import FrontierResearch.CompatibleSubstitutions.OneHeadTest
import FrontierResearch.ExtraArgument.Bound
import FrontierResearch.ExtraArgument.Early.Rigid
import FrontierResearch.ExtraArgument.Early.Short
import FrontierResearch.ExtraArgument.Persistence
import FrontierResearch.ExtraArgument.Runs
import FrontierResearch.SingletonControl
import FrontierResearch.OuterRulesControl
import FrontierResearch.ClosedIdentityControl
import FrontierResearch.SameSubjectControl
import FrontierResearch.TypedDiamondControl
import FrontierResearch.DisjointProductControl
import FrontierResearch.SortArgumentControl
import FrontierResearch.DeferredSortControl
import FrontierResearch.NormalIdentityControl
import FrontierResearch.NormalPairControl
import FrontierResearch.BareStopTest
import FrontierResearch.MarkedStopControl
import FrontierResearch.ArgumentCriterionControl
import FrontierResearch.SortedBodyControl
import FrontierResearch.FinitePlanControl
import FrontierResearch.IdentityMapControl
import FrontierResearch.IdentityMapReflect
import FrontierResearch.RequestSupportControl
import FrontierResearch.LocalBodiesControl
import FrontierResearch.FailedReturnControl
import FrontierResearch.LambdaInputControl
import FrontierResearch.LiteralIdentityControl
import FrontierResearch.NormalReturnChainControl
import FrontierResearch.NormalTelescopeControl
import FrontierResearch.SupplyReturnSorted
import FrontierResearch.SupplyReturnResidual
import FrontierResearch.DependentTransportCriterion
import FrontierResearch.DependentTransportReturn
import FrontierResearch.ClosedReturnLong
import FrontierResearch.DependentDomainControl
import FrontierResearch.DependentSpineIdentity
import FrontierResearch.SingleChangeFinal
import FrontierResearch.ActualIdentityFinal
import FrontierResearch.VisibleArgumentFinal
import FrontierResearch.AppliedHoleFinal
import FrontierResearch.FreshAppliedFinal
import FrontierResearch.TwoActualIterate
import FrontierResearch.LastCallFinal
import FrontierResearch.SortInputsFinal
import FrontierResearch.PrincipalSupplyFinal
import FrontierResearch.NormalLossFinal
import FrontierResearch.PolyReturnFinal
import FrontierResearch.FixedPredicateFinal
import FrontierResearch.PredicateBinderFinal
import FrontierResearch.PredicateUseFinal
import FrontierResearch.UpperCallFinal
import FrontierResearch.PredicateHeadTests
import FrontierResearch.DependentReadHandles
import FrontierResearch.ResidualCallHandles
import FrontierResearch.DomainDescentCheck
import FrontierResearch.InteriorSupplyFinal
import FrontierResearch.PenultimateFinal
import FrontierResearch.ThreeInputsFinal
import FrontierResearch.RigidPrefixFinal
import FrontierResearch.PendingDomainFinal
namespace FrontierResearch
open Tm

/-- In a one-declaration context, index zero can only get a reduct of its type. -/
theorem singleton {S : Type _} {P : Spec S} {A T : Tm S}
    (h : R P [A] (var 0) T) : Red (A.ren Nat.succ) T := by
  generalize eg : [A] = Γ at h
  generalize em : (var 0 : Tm S) = m at h
  induction h with
  | start _ => cases eg; exact .refl
  | @wk _ m _ _ _ _ _ _ _ => cases m <;> cases em
  | reduce _ _ r ih => exact .trans (ih eg em) r
  | conv e => cases e
  | _ => cases em

namespace Example

def star : Tm Unit := sort ()
def P : Spec Unit := ⟨fun _ _ => True, fun _ _ _ => True⟩
def target := app (lam star (var 0)) star

theorem sorted (k : Mode) : Has P k [star] target star := by
  have h : Has P k [] star star := .ax trivial
  have hv : Has P k [star] (var 0) star := .start h
  have hp : Has P k [] (pi star star) star := .prod h (.wk h h) trivial
  have hd : Has P k [] target star := .app (.abs hv hp) h
  exact Has.wk hd h

theorem contracts : Red target star := .beta

theorem ordinary : D P [star] (var 0) target :=
  .conv rfl (.start (.ax (t := ()) trivial)) (sorted _) (.symm (.red contracts))

theorem historical : Final P [star] (var 0) target :=
  .inr ⟨star, (), .start (.ax (t := ()) trivial), sorted _, contracts⟩

theorem impossible : ¬ Printed P [star] (var 0) target := by
  intro h
  have r : Red (sort ()) target := singleton (Rules.printed_iff.mp h)
  cases r.fromSort

end Example
open Example

theorem separation : D P [star] (var 0) target ∧ Final P [star] (var 0) target ∧
    ¬ Printed P [star] (var 0) target :=
  ⟨ordinary, historical, impossible⟩

end FrontierResearch
