import FrontierResearch.PredicateHeadStep

namespace FrontierResearch.PredicateHead
open Tm Regular
open NormalTelescope (Rules Tel dummy system prod seven Blocks)
open NormalReturn (arr)
open PredicateBinder (PairData before delay testTy)
open ClosedReturn (Lost)
open Erasing (One)
open ActualIdentity (ident Crossing hvar)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e q s t : S} {C X Y U V W I : Tm S}
  {p₀ u v b c d f g h m r w x z : Tm S} {σ : Nat → Tm S} {j k l lo : Nat}

/-- The delayed comparison premise only. -/
def Delayed (P : Spec S) (e : S) (p₀ : Tm S) :=
  ∃ U, Red (app p₀ (before e)) (dummy e U) ∧ ∃ s, R P [] U (sort s)

structure Boundary (P : Spec S) (e : S) (Y C X V : Tm S) : Prop where
  crossing : Crossing P e Y C X V
  comparison : PairData P e (trial e X Y C X) (C.inst (delay X (ident Y))) (C.inst (ident Y))
  persists : ∀ {W}, Red X W → R P [] (trial e X Y C W) (testTy e)
  step : One (C.inst (delay X (ident Y))) (C.inst (delay V (ident Y)))
  sorted : R P [] (C.inst (delay X (ident Y))) (sort e)
  shiftedLoss : ∀ {W}, Red V W → Lost P [] (C.inst (delay W (ident Y)))
  threshold : ∀ {W}, Red V W → ¬ Delayed P e (trial e X Y C W)
  uniform : ∀ {m}, Red (delay X (ident Y)) m → R P [] m (arr Y Y)

def Exact (P : Spec S) (e : S) (lo : Nat) :=
  ∃ Z Γ σ X V, Tel P Z ∧ Blocks P Z Γ σ ∧ lo < Γ.length ∧ 2 ≤ Γ.length ∧
    R P Z (seven e) (sort e) ∧ (seven e).sub σ = seven e ∧
    Red (ActualIdentity.old Z (seven e)) X ∧
    Boundary P e (prod Z (seven e)) (ActualIdentity.body e Z Γ σ (seven e) (hvar Γ)) X V

theorem exactBoundary (r : Rules P e) (v : ActualIdentity.Exact P e lo) : Exact P e lo := by
  obtain ⟨Z, Γ, σ, X, V, z, d, hi, l, x, k, _, j, h, _, _, no, _⟩ := v
  have b := (arms r h .refl).1
  have c := (arms r h .refl).2
  refine ⟨Z, Γ, σ, X, V, z, d, hi, l, x, k, j, h,
    ⟨good r h .refl, b.red, ⟨_, start r h⟩, c⟩, fun u => good r h u, ?_, start r h,
    fun t => shifted r z x d.supply h (no .refl) t, ?_, fun t => everywhere r h t⟩
  · obtain ⟨_, w⟩ := h.rest
    have f := (atDelay r h .refl).1
    have g := FixedPredicate.delayId r h.first (ActualIdentity.identity r h.domain)
      (Conv.red (h.step.one.red.trans w.red)).symm
    rw [ActualIdentity.plug (q := delay X (ident (prod Z (seven e)))) r z x d.supply g,
       ActualIdentity.plug r z x d.supply f]
    exact once (.funPos (.ann h.step.one)) _ _ _ _ _
  intro W t
  exact noResult r (arms r h (h.step.one.red.trans t)).1 (shifted r z x d.supply h (no .refl) t)

theorem refutes (t : Exact P e lo) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ := t
  exact h.crossing.notEP

theorem universal (lo : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Exact system none lo :=
  ⟨fun h => exactBoundary NormalTelescope.rules ((ActualIdentity.exactUniversal lo).mp h),
    fun t h => refutes t (NormalTelescope.systemEP h)⟩

theorem single (lo : Nat) : (¬ EP Delay.P) ↔ Exact Delay.P () lo :=
  ⟨fun h => exactBoundary NormalTelescope.starRules ((ActualIdentity.exactSingle lo).mp h),
    refutes⟩

end FrontierResearch.PredicateHead
