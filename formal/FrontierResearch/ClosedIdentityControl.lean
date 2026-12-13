import FrontierResearch.OuterRulesControl
import FrontierResearch.ClosedIdentityInput

namespace FrontierResearch.OneEntry.Identity
open Tm Label Regular
open HeadCall (CanType Recover)
open PairWitness (up)
open Control (U V W)
open FreshSpine (variableOnly)

variable {X Y T : Term}

/-- Even allowing the identity to reduce before matching does not help. -/
theorem matchOnly (w : ∃ Z, Red (ident X) Z ∧ R Q [] Z (arrow X Y)) : Red X Y := by
  obtain ⟨_,l,v⟩ := w
  obtain ⟨_,_,rfl,k,t⟩ := Root.fromLam l
  cases variableOnly t
  obtain ⟨_,_,eq,_,p⟩ := (identityType v).pi_inv
  cases eq
  have r := p.ren Nat.pred
  unfold up at r
  rw [Thin.lower,Thin.lower] at r
  exact k.trans r

theorem matching (x : R Q [] X (sort a)) :
    (∃ Z, Red (ident X) Z ∧ R Q [] Z (arrow X Y)) ↔ Red X Y :=
  ⟨matchOnly,fun r => ⟨_,.refl,.reduce rfl (identity x) (.pi .refl (r.ren Nat.succ))⟩⟩

theorem fork :
    R Q [] (call (wrap U) (wrap V)) (result (wrap U) (wrap V)) ∧
    CanType Q [] (after (wrap U)) ∧
    (¬ ∃ Z, Red (ident (wrap U)) Z ∧ R Q [] Z (arrow (wrap U) (wrap V))) ∧
    ¬ Red (wrap V) (wrap U) := by
  have m := typed Control.square
  have z : Answer (wrap U) :=
    ⟨_,.pi .refl Control.square.left.red,extend Control.answer.1⟩
  refine ⟨m,(exactOnCall m).mp z,?_,?_⟩
  · intro y
    obtain ⟨_,_,eq,_,p⟩ := (matchOnly y).pi_inv
    cases eq
    have t := ProductHead.belowRoot (A := Outer.E₀) (b := Outer.W₁) (a := Outer.E₀)
      (X := Outer.E₀) (Y := Outer.H) p
    obtain ⟨_,_,e,_,q⟩ := t.pi_inv
    cases e
    cases q.fromSort
  · intro h
    obtain ⟨_,_,eq,_,p⟩ := h.pi_inv
    cases eq
    obtain ⟨_,_,e,_⟩ := p.pi_inv
    cases e

/-- Being able to type the identity is not enough. This annotation
    gives no typed start for any Y, and no reduct of the contractum works. -/
theorem noInput :
    R Q [] (ident (sort a)) (arrow (sort a) (sort a)) ∧
    (¬ ∃ Y, CanType Q [] (call (sort a) Y)) ∧ ¬ Recover Q [] (after (sort a)) := by
  have x : R Q [] (sort a) (sort a) := .ax Ax.first
  have bad : ¬ ∃ Z, R Q [] Z (sort b) ∧ Conv (sort a) Z := by
    rintro ⟨_,w,k⟩
    obtain ⟨_,r,t⟩ := k.join
    rw [r.fromSort] at t
    cases Uniqueness.view (Subject.reduction (Subject.sound w) t) with
    | ax i c =>
      cases Uniqueness.sortEq c
      cases i
  refine ⟨identity x,fun h => bad ((inputs x).mp h),?_⟩
  intro h
  obtain ⟨_,l,z⟩ := extract h
  exact bad ⟨_,z,.red l⟩

end FrontierResearch.OneEntry.Identity
