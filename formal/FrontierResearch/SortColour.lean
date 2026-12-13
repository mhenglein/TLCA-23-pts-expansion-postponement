import FrontierResearch.Pivotal
import FrontierResearch.SortPaths

namespace FrontierResearch.SortColour
open Tm Regular Spines Alternating Pivotal Uniqueness
universe u

/-- Sort names can differ. Only their colours must agree at an axiom
    and a product must have the codomain colour, opposite its domain. -/
structure Rules {S : Type u} (P : Spec S) (c : S → Bool) : Prop where
  ax : ∀ {s t u}, P.ax s t → P.ax s u → c t = c u
  rule : ∀ {s t u}, P.rule s t u → c s ≠ c u ∧ c t = c u

variable {S : Type u} {P : Spec S} {c : S → Bool} {Γ : List (Tm S)}
  {A B T U X Y m n : Tm S} {s t : S}

/-- Every pair licensed by the signature has one colour. -/
private theorem jointColour (r : Rules P c) (p : SortPaths.Joint P s t) : c s = c t := by
  induction p with
  | diag => rfl
  | ax x y => exact r.ax x y
  | prod p q _ _ _ ih => exact (r.rule p).2.symm.trans (ih.trans (r.rule q).2)

theorem uniqueColour (r : Rules P c) (g : D P Γ m (sort s)) (h : D P Γ n (sort t))
    (q : Conv m n) : c s = c t :=
  jointColour r (SortPaths.joint g h q)

/-- Define a total colouring. Only the value on sorted types matters. -/
noncomputable def paint (P : Spec S) (c : S → Bool) (x : Node S) : Bool := by
  classical
  exact decide (∃ t, D P x.ctx x.type (sort t) ∧ c t = true)

theorem value (r : Rules P c) {x : Node S} (k : D P x.ctx x.type (sort s)) :
    paint P c x = c s := by
  classical
  unfold paint
  cases e : c s with
  | true => exact decide_eq_true ⟨s, k, e⟩
  | false =>
    apply decide_eq_false
    rintro ⟨t, d, p⟩
    exact Bool.false_ne_true (e.symm.trans ((uniqueColour r k d (.red .refl)).trans p))

/-- Adding an argument of the starting colour cannot change any list.
    The codomain retains that colour after each actual substitution. -/
theorem omitSame (r : Rules P c) {M : Pool S} {y : Node S} {args : List (Tm S)}
    (k : D P Γ T (sort s)) (e : paint P c y = c s)
    (path : Spine P (usePool (add M y)) Γ T args U) :
    Spine P (usePool M) Γ T args U := by
  induction path generalizing s with
  | nil q => exact .nil q
  | cons q d g a _ ih =>
    cases view d with
    | prod u v triple convert =>
      cases sortEq convert
      have eq := e.trans (uniqueColour r k d q)
      refine .cons q d g ?_ (ih (instantiate v g) (eq.trans (r.rule triple).2.symm))
      rcases a with z | z
      · exact z
      · subst y
        exact ((r.rule triple).1 ((value r u).symm.trans eq)).elim

theorem colours (r : Rules P c) : Colours P (paint P c) := by
  rintro x y ⟨M, _, _, _, g, no⟩ e
  apply no
  refine ⟨g.1, g.2.1, ?_⟩
  obtain ⟨s, k⟩ := g.2.1
  intro Δ ρ w args U path V p
  exact g.2.2 w (omitSame r (s := s) (w.ordinary k) (e.symm.trans (value r k)) path) p

theorem postponement (r : Rules P c) : EP P := coloured (colours r)

end FrontierResearch.SortColour
