import FrontierResearch.ColourConflict

namespace FrontierResearch.RuleColour
open Tm Regular Uniqueness Spines Alternating Pivotal ColourConflict
universe u
variable {S : Type u} {P : Spec S} {c : S → Bool} {Γ : List (Tm S)}
  {A B T X U a : Tm S} {s : S} {x y : Node S}

/-- Only one representative needs to be ordinarily sorted. -/
def AtSort (P : Spec S) (Γ : List (Tm S)) (T : Tm S) (s : S) :=
  ∃ X, Conv T X ∧ D P Γ X (sort s)

noncomputable def paint (P : Spec S) (c : S → Bool) (x : Node S) : Bool := by
  classical
  exact decide (∃ s, AtSort P x.ctx x.type s ∧ c s = true)

/-- At an endpoint all sorted representatives have the same colour.
    This may fail elsewhere, even at a literal sort. -/
theorem value (r : Alternates P c) (g : Gap P x) (v : AtSort P x.ctx x.type s) :
    paint P c x = c s := by
  classical
  unfold paint
  cases e : c s with
  | true => exact decide_eq_true ⟨s, v, e⟩
  | false =>
    apply decide_eq_false
    obtain ⟨_, q, d⟩ := v
    rintro ⟨t, ⟨_, u, h⟩, p⟩
    have ne : c s ≠ c t := fun k => Bool.false_ne_true (e.symm.trans (k.trans p))
    obtain ⟨_, l, _, t⟩ := tree r d h (q.symm.trans u) ne
    exact TreeGap.excluded g t (q.trans (.red l))

/-- Use the sorting of the common reduct. The chosen product and
    the actual argument may both have other, conflicting sortings. -/
theorem advance (r : Alternates P c) (v : AtSort P Γ T s)
    (q : Conv T (pi A B)) (d : D P Γ a A) :
    ∃ i j, AtSort P Γ A i ∧ AtSort P Γ (B.inst a) j ∧ c i ≠ c s ∧ c j = c s := by
  obtain ⟨_, k, u⟩ := v
  obtain ⟨_, l, p⟩ := (k.symm.trans q).join
  obtain ⟨_, _, rfl, al, be⟩ := p.pi_inv
  cases view (Subject.reduction u l) with
  | prod dl de rule eq =>
    cases sortEq eq
    have h := instantiate de (.conv rfl d dl (.red al))
    exact ⟨_, _, ⟨_, .red al, dl⟩, ⟨_, .red (be.sub (single a)), h⟩, r rule⟩

/-- Only y needs to be outside the smaller class. Along the rest of
    the list we retain one available colour, without requiring uniqueness. -/
theorem omitSame (r : Alternates P c) {M : Pool S} {args : List (Tm S)}
    (g : Gap P y) (v : AtSort P Γ T s) (e : paint P c y = c s)
    (path : Spine P (usePool (add M y)) Γ T args U) :
    Spine P (usePool M) Γ T args U := by
  induction path generalizing s with
  | nil q => exact .nil q
  | cons q d k h _ ih =>
    obtain ⟨_, _, i, j, diff, same⟩ := advance r v q k
    refine .cons q d k ?_ (ih j (e.trans same.symm))
    rcases h with z | z
    · exact z
    · subst y
      exact (diff ((value r g i).symm.trans e)).elim

theorem colours (r : Alternates P c) : Colours P (paint P c) := by
  intro x y edge e
  obtain ⟨i, j⟩ := endpoints edge
  obtain ⟨_, _, _, _, g, no⟩ := edge
  obtain ⟨s, k⟩ := g.2.1
  have z := value r i (s := s) ⟨_, .red .refl, k⟩
  apply no
  refine ⟨g.1, g.2.1, ?_⟩
  intro Δ ρ w args U path V p
  have v : AtSort P Δ (x.type.ren ρ) s := ⟨_, .red .refl, w.ordinary k⟩
  exact g.2.2 w (omitSame r j v (e.symm.trans z) path) p

/-- No axiom, functionality or normalization condition is imposed. -/
theorem postponement (r : Alternates P c) : EP P := coloured (colours r)

end FrontierResearch.RuleColour
