import FrontierResearch.PredicateUseBoundary

namespace FrontierResearch.PredicateUse
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh underOne)
open NormalTelescope (Rules Tel Supply prod feed dummy wrap closedRen closed anywhere check system)
open NormalReturn (arr arrRen)
open SingleChange (SomeSort)
open TwoActual (Input)
open ClosedReturn (H identity Lost)
open SingleChange (Change Trial tag packClosed arrow longer concat)
open HeadCall (CanType Recover)
open ActualIdentity (ident)
open TwinStream (Head)
open NormalTelescope (applyConv dummySort)
open MarkedStop (Hide)
open Delay (advance)
open FixedPredicate (Track still varStill variableAt openLam present)
open NormalTelescope (abs tail closeAbs closeProd)
open TwoActual (Six)
open PredicateBinder (PairData Failure before after base testTy delay predTy normal use applyTo)
open PrefixCalls (Walk)
open DelayedTree (Stable Fixed)
open NormalTelescope (scope)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p q s t o : S}
  {A B C L X Y T U V W I E F G M N f g b c a d m n z : Tm S}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j k l lo : Nat}
  {R₀ D₀ p₀ r z₀ H₀ J K O y h u w : Tm S}

open PredicateBinder (packed predicate family)
open NormalLoss (Pinned)

def Double (P : Spec S) (e : S) :=
  ∃ A Z E σ I, Input P e (A :: Z) E σ ∧ Pinned P e Z A E σ ∧
    let p₀ := packed e Z A E σ
    NF p₀ ∧ uses p₀ = 2 ∧ PairData P e p₀ I (E.sub σ) ∧
    ¬ GoodType e (Z.length+1) (sh A) ∧ Lost P [] (E.sub σ)

theorem double (r : Rules P e) (lo : Nat) : ¬ Six P e lo ↔ Double P e := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, v, k, l⟩ := NormalLoss.boundary r h
    obtain ⟨_, x, a, g⟩ := NormalLoss.recast v k l
    obtain ⟨n, _, d⟩ := PredicateBinder.comparison x a
    exact ⟨_, _, _, _, _, x, a, n, packedCount x a.formal, d, unstable x a g, g⟩
  · rintro ⟨_, _, _, _, _, _, _, n, _, d, _, l⟩
    exact (PredicateBinder.normalTests r lo).bad.mpr ⟨_, _, _, d, n, l⟩

theorem twice (r : Rules P e) (lo : Nat) :
    ¬ Six P e lo ↔ Failure P e (fun p => NF p ∧ uses p = 2) := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, _, _, _, n, y, d, _, l⟩ := (double r lo).mp h
    exact ⟨_, _, _, d, ⟨n, y⟩, l⟩
  · rintro ⟨_, _, _, d, ⟨n, _⟩, l⟩
    exact (PredicateBinder.normalTests r lo).bad.mpr ⟨_, _, _, d, n, l⟩

def Direct (P : Spec S) (e : S) :=
  ∃ X Y V C I, ActualIdentity.Crossing P e Y C X V ∧
    let p₀ := predicate e X (family e X C) (ident Y)
    uses p₀ = 1 ∧ PairData P e p₀ I (C.inst (ident Y)) ∧ ¬ Walk 0 X V ∧
      ¬ Meets 0 X X ∧ Lost P [] (C.inst (ident Y))

theorem direct (r : Rules P e) (a : ActualIdentity.Exact P e lo) : Direct P e := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, d, _⟩ := a
  obtain ⟨_, h⟩ := d.rest
  have k := d.step.one.red.trans h.red
  have y := ActualIdentity.identity r d.domain
  exact ⟨_, _, _, _, _, d, directCount r d.first d.body y,
    PredicateBinder.direct r d.first d.body y (Conv.red k).symm, noWalk d, noMeet d, d.plugged⟩

end FrontierResearch.PredicateUse
