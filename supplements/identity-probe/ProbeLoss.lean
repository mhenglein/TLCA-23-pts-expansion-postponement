import ProbePeel

namespace FrontierResearch.IdentityProbe
open Tm Regular Root Spines Alternating IdentityEdge
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H body)
open ContextStep (sh)
open PredicateUse (count uses)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {Γ Δ : List (Tm S)}
  {X Y A B T U f d k i m n a b c g h : Tm S}

/-- Every actual request descends either from an early stage with the
    inputs independently reduced, or from the literal inner contractum. -/
theorem split (r : Rules P e) (p : Red (app (bridge e T (lam T b) d) (identity e)) m) :
    Early e T (lam T b) d m ∨ Red (b.inst d) m := by
  rcases toCall r p with x | y
  · exact .inl x
  obtain ⟨_, _, q, t, z⟩ := fromApp y
  rcases z with rfl | ⟨_, _, rfl, k⟩
  · exact .inl ⟨_, _, _, .refl, q, t, .call⟩
  · obtain ⟨_, _, eq, _, u⟩ := fromLam q
    cases eq
    exact .inr (((u.sub (Tm.single d)).trans (Root.arg _ t)).trans k)

/-- This uses failure of every further e-sorting. It does not require
    failure at every assignment. -/
theorem after (r : Rules P e) (x : Input P Γ e T (lam T b) d)
    (p : Red (app (bridge e T (lam T b) d) (identity e)) m)
    (n : ¬ ∃ y, Red m y ∧ R P Γ y (sort e)) : Red (b.inst d) m := by
  rcases split r p with j | h
  · exact (n (j.recover r x)).elim
  · exact h

theorem lossIff (r : Rules P e) (x : Input P Γ e T (lam T b) d) :
    ∀ m, ¬ Recover P Γ m →
      (Red (app (bridge e T (lam T b) d) (identity e)) m ↔ Red (b.inst d) m) := by
  intro m n
  constructor
  · intro p
    apply after r x p
    rintro ⟨_, q, y⟩
    exact n ⟨_, q, _, y⟩
  · exact fun w => (ClosedReturn.reveal e T (lam T b) d).trans (.trans .beta w)

theorem Input.later (r : Rules P e) (x : Input P Γ e T (lam T b) d) :
    R P Γ (b.inst d) (sort e) ∧ ∃ m, Red (b.inst d) m ∧ ¬ Recover P Γ m := by
  obtain ⟨_, w, h⟩ := x.intro
  cases w
  obtain ⟨_, y, v⟩ := x.loss
  exact ⟨instantiate h x.arg, _, (lossIff r x _ v).mp
    ((ClosedReturn.reveal e T (lam T b) d).trans y), v⟩

end FrontierResearch.IdentityProbe
