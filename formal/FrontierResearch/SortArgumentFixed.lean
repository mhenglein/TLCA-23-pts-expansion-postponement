import FrontierResearch.SortArgumentSize

namespace FrontierResearch.SortArgument
open Tm Regular Uniqueness
open HeadCall (CanType)
open Universal (Ω)
open PairWitness (nodes)
universe u v
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {W T : Tm S} {e : S}

/-- In this test only ordinary typing and R validity are assumed.
    The declarations have no prescribed shape. -/
def Fixed (P : Spec S) (e : S) :=
  ∀ {Γ T}, Valid P .only Γ → D P Γ (five e) T → CanType P Γ (five e)

theorem ofEP (ep : EP P) : Fixed P e := by
  intro Γ T _ d
  obtain ⟨_,_,k⟩ := Repair.drop (ep _ _ _ d)
  exact ⟨_,k⟩

theorem ordinary (r : ContextInput.Rules P e) (only : ∀ {s}, P.ax e s → s = e)
    (out : ∀ {s t}, P.rule s t e → t = e) (t : Fixed P e) : Test P e := by
  intro Γ W w d
  obtain ⟨B,h⟩ := expose only d
  have m := applyAtSort r w h
  cases Uniqueness.view (Subject.reduction (Subject.sound w) h) with
  | prod _ b j c =>
    cases Uniqueness.sortEq c
    cases out j
    have u := (valid (Subject.sound w)).sorts r.ax
    have v := instantiate b u
    have s := (valid (Subject.sound m)).sorts r.ax
    exact t (valid m) (.abs (.wk (Subject.sound m) s)
      (.prod s (.wk (.wk v (Subject.sound w)) s) (r.rule _)))

theorem universalFixed : (∀ (I : Type v) (H : Spec I), EP H) ↔ Fixed Ω none := by
  rw [criterion]
  exact ⟨fun t => ofEP (HeadCall.fixed.mpr
      (calls ContextForce.rules (restrict ContextForce.rules t))),
    ordinary ContextForce.rules (by rintro (_|_) a; rfl; cases a)
      (fun j => (DisjointProduct.ruleFresh j).mpr rfl)⟩

theorem diagonalFixed : EP Delay.P ↔ Fixed Delay.P () :=
  ⟨ofEP,fun t => single.mpr (ordinary ⟨trivial,fun _ => trivial⟩
    (fun _ => rfl) (fun _ => rfl) t)⟩

/-- If the one-sort problem fails then five nodes are necessary and
    sufficient for failure to find *any* R type in an R-valid context. -/
theorem sharp : ¬ EP Delay.P ↔
    ∃ Γ T, Valid Delay.P .only Γ ∧ D Delay.P Γ (five ()) T ∧
      ¬ CanType Delay.P Γ (five ()) ∧
      ∀ {Δ m U}, Valid Delay.P .only Δ → D Delay.P Δ m U →
        nodes m < nodes (five ()) → CanType Delay.P Δ m := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro h
    apply bad
    apply diagonalFixed.mpr
    intro Γ T v d
    apply Classical.byContradiction
    intro n
    exact h ⟨Γ,T,v,d,n,fun u a k => smaller (functionalReforms Reflection.oneSort.1) u a k⟩
  · rintro ⟨_,_,v,d,n,_⟩ ep
    exact n (ofEP ep v d)

end FrontierResearch.SortArgument
