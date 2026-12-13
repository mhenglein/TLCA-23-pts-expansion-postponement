import FrontierResearch.Demand

namespace FrontierResearch.DirectDemand
open Tm Demand TwinStream HeadFrame WeakHead Regular Uniqueness
universe u
variable {S : Type u} {m n T A B X Y f a : Tm S} {P : Spec S} {Γ : List (Tm S)}
  {i : Nat}

/-- Removing a weakening from a raw path requires no typing. -/
private theorem drop (h : Ready (A.ren Nat.succ)) : Ready A := by
  obtain ⟨_,_,k⟩ := h
  have q := mapHead k (single A)
  rw [← inst, inst_ren_succ] at q
  exact ⟨_,_,q⟩

/-- Find the product required by a direct use, even if the call lies
    under further binders or in a type annotation. -/
theorem required (d : D P Γ m T) (l : Lookup Γ i A) (u : Uses i m) : Ready A := by
  induction m generalizing Γ i A T with
  | var | sort => cases u
  | app f a ih ia =>
    cases view d with
    | app g h _ =>
      rcases u with e|u|u
      · subst f
        cases view g with
        | varAt k c =>
          cases lookupEq k l
          obtain ⟨_,p,q⟩ := c.join
          obtain ⟨_,_,rfl,_,_⟩ := q.pi_inv
          exact readyOf (standard p)
      · exact ih g l u
      · exact ia h l u
  | pi L b il ib =>
    cases view d with
    | prod g h _ _ =>
      rcases u with u|u
      · exact il g l u
      · exact drop (ib h (.succ l) u)
  | lam L b il ib =>
    cases view d with
    | abs g h _ =>
      rcases u with u|u
      · obtain ⟨_,k⟩ := domain h
        exact il k l u
      · exact drop (ib g (.succ l) u)

private def isVar (i : Nat) (m : Tm S) : Decidable (m = var i) := by
  cases m with
  | var j =>
    by_cases e : j = i
    · exact isTrue (congrArg var e)
    · exact isFalse (fun h => e (Tm.var.inj h))
  | sort | app | lam | pi => exact isFalse (by intro h; cases h)

private def used (i : Nat) : (m : Tm S) → Decidable (Uses i m)
  | var _ | sort _ => isFalse (fun h => h)
  | app f a => by
    letI := isVar i f
    letI := used i f
    letI := used i a
    unfold Uses
    infer_instance
  | lam A b | pi A b => by
    letI := used i A
    letI := used (i+1) b
    unfold Uses
    infer_instance

/-- Build the record for the subject. Only the abstraction case
    needs the extra product and uses the record for its domain. -/
theorem record (d : D P Γ m T) : Safe m := by
  induction d with
  | ax => exact .sort
  | start => exact .var
  | wk _ _ h _ => exact h.ren Nat.succ
  | prod _ _ _ h k => exact .pi h k
  | app _ _ h k => exact .app h k
  | conv _ _ _ _ h _ => exact h
  | reduce bad => cases bad
  | @abs Γ A b B s g _ h k =>
    cases k with
    | pi x _ =>
      letI := used 0 b
      by_cases u : Uses 0 b
      · obtain ⟨_,_,p⟩ := drop (required g .zero u)
        exact .live x h p (x.head p)
      · exact .idle x h u

/-- Choose a lambda whose own variable is used as a function and
    report the annotation as it stands at that binding depth. -/
def Select (X : Tm S) : Tm S → Prop
  | var _ | sort _ => False
  | lam A b => (X = A ∧ Uses 0 b) ∨ Select X A ∨ Select X b
  | app f a | pi f a => Select X f ∨ Select X a

/-- The smaller term is the first argument of this relation. -/
def Next (X m : Tm S) := ∃ A B, Head m (pi A B) ∧ Select X (pi A B)

theorem child (g : Safe m) (k : Select X m) : Acc Next X := by
  induction g generalizing X with
  | var | sort => cases k
  | app _ _ u v | pi _ _ u v =>
    rcases k with k|k
    · exact u k
    · exact v k
  | idle _ _ no u v =>
    rcases k with ⟨_,p⟩|k|k
    · exact False.elim (no p)
    · exact u k
    · exact v k
  | live _ _ path _ u v w =>
    rcases k with ⟨rfl,_⟩|k|k
    · constructor
      rintro y ⟨_,_,p,j⟩
      rw [same p path rfl rfl] at j
      exact w j
    · exact u k
    · exact v k

theorem accessible (d : D P Γ m T) : Acc Next m := by
  constructor
  rintro x ⟨_,_,h,k⟩
  exact child ((record d).head h) k

/-- Chains may choose unrelated positions and expressions at every step. -/
theorem finite (W : Nat → Tm S) (d : D P Γ (W 0) T) :
    ¬ (∀ i, Next (W (i+1)) (W i)) := by
  intro chain
  suffices ∀ t, Acc Next t → ∀ i, W i ≠ t from this _ (accessible d) 0 rfl
  intro t h
  induction h with
  | intro t _ ih =>
    rintro i rfl
    exact ih _ (chain i) (i+1) rfl

end FrontierResearch.DirectDemand
