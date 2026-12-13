import FrontierResearch.SortWitness

namespace FrontierResearch.ResultTail
open Tm Regular Uniqueness SortWitness
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {m n T U A B X Y Z a : Tm S} {s t : S}

/-- The distinguished endpoint belongs to the *target* context.
    Only the rightmost result of a sequence of products may change. -/
inductive Tail : Tm S → Tm S → Tm S → Prop
  | same {y m : Tm S} : Tail y m m
  | endAt {y m : Tm S} : Conv m y → Tail y m y
  | literal {y m : Tm S} {p : S} : Red m (sort p) → Tail y m (sort p)
  | cod {y d b c : Tm S} : Tail (y.ren Nat.succ) b c → Tail y (pi d b) (pi d c)

theorem Tail.conv (h : Tail Y T U) : Conv T U := by
  induction h with
  | same => exact .red .refl
  | endAt g => exact g
  | literal r => exact .red r
  | cod _ i => exact piCod _ i

theorem Tail.sub (h : Tail Y T U) (σ : Nat → Tm S) :
    Tail (Y.sub σ) (T.sub σ) (U.sub σ) := by
  induction h generalizing σ with
  | same => exact .same
  | endAt g => exact .endAt (convSub g _)
  | literal r => exact .literal (r.sub _)
  | cod _ i =>
    have k := i (lift σ)
    rw [sub_ren_succ] at k
    exact .cod k

theorem Tail.up (h : Tail Y T U) :
    Tail (Y.ren Nat.succ) (T.ren Nat.succ) (U.ren Nat.succ) := by
  rw [ren_as_sub, ren_as_sub, ren_as_sub]
  exact h.sub _

theorem Tail.inst (h : Tail (Y.ren Nat.succ) T U) (a : Tm S) :
    Tail Y (T.inst a) (U.inst a) := by
  have k := h.sub (single a)
  rwa [← Tm.inst, inst_ren_succ] at k

/-- In the terminal case the old type may reduce in any direction.
    The new assignment can stay at the endpoint until a binder is formed. -/
theorem Tail.project (h : Tail Y T U) (r : Red T X) :
    ∃ Z, Tail Y X Z ∧ Red U Z := by
  induction h generalizing X with
  | same => exact ⟨_, .same, r⟩
  | endAt g => exact ⟨_, .endAt ((Conv.red r).symm.trans g), .refl⟩
  | literal k =>
    obtain ⟨_, e, t⟩ := ((Conv.red r).symm.trans (.red k)).join
    cases t.fromSort
    exact ⟨_, .literal e, .refl⟩
  | cod _ i =>
    obtain ⟨_, _, rfl, d, b⟩ := r.pi_inv
    obtain ⟨_, c, p⟩ := i b
    exact ⟨_, .cod c, .pi d p⟩

theorem Tail.product (p : NoPi Y) (h : Tail Y (pi A B) U) :
    ∃ C, U = pi A C ∧ Tail (Y.ren Nat.succ) B C := by
  cases h with
  | same => exact ⟨_, rfl, .same⟩
  | endAt g => exact False.elim (transferPi p g.symm .refl)
  | literal r => obtain ⟨_, _, e, _⟩ := r.pi_inv; cases e
  | cod c => exact ⟨_, rfl, c⟩

theorem Tail.atSort (h : Tail Y (sort s) T) : Red T (sort s) := by
  obtain ⟨_, r, g⟩ := h.conv.join
  rwa [r.fromSort] at g

/-- The endpoint needs only an actual sorting and a proof that it
    cannot become a product. It may or may not reduce to a sort. -/
structure Ready (P : Spec S) (Γ : List (Tm S)) (Y : Tm S) : Prop where
  noPi : NoPi Y
  sorted : ∃ p, R P Γ Y (sort p)

theorem Ready.up (v : Ready P Γ Y) (h : R P Γ A (sort s)) :
    Ready P (A :: Γ) (Y.ren Nat.succ) := by
  obtain ⟨_, d⟩ := v.sorted
  refine ⟨?_, _, .wk d h⟩
  intro _ _ r
  have k := r.ren Nat.pred
  rw [Thin.lower] at k
  exact v.noPi k

/-- When the sort differs, the two sorting proofs themselves supply
    the path to a literal sort. No decision of reachability is needed. -/
theorem reform (v : Ready P Γ Y) (d : R P Γ T (sort s)) (h : Tail Y T U) :
    ∃ V, Red U V ∧ Tail Y T V ∧ R P Γ V (sort s) := by
  induction h generalizing Γ s with
  | same => exact ⟨_, .refl, .same, d⟩
  | literal r => exact ⟨_, .refl, .literal r, ChangeSubst.preserves (.tree r .leaf) d⟩
  | endAt g =>
    obtain ⟨_, k⟩ := v.sorted
    obtain ⟨_, l, r⟩ := g.join
    rcases alternatives (Subject.reduction (Subject.sound d) l)
        (Subject.reduction (Subject.sound k) r) with e | ⟨_, z⟩ | ⟨_, _, z⟩
    · cases e
      exact ⟨_, .refl, .endAt g, k⟩
    · exact ⟨_, r.trans z, .literal (l.trans z),
        ChangeSubst.preserves (.tree (l.trans z) .leaf) d⟩
    · exact False.elim (v.noPi (r.trans z))
  | cod _ i =>
    obtain ⟨_, _, x, b, rule⟩ := Pair.form d
    obtain ⟨_, r, c, z⟩ := i (v.up x) b
    exact ⟨_, .pi .refl r, .cod c, .prod x z rule⟩

end FrontierResearch.ResultTail
