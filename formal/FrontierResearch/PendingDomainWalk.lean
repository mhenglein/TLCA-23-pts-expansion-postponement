import FrontierResearch.PendingDomain

namespace FrontierResearch.PendingDomain
open Tm Regular
open InteriorSupply (ann)
open ResidualCall (Site)
open RigidPrefix (Fixes Accept Fits Mark)
open Erasing (One)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {q s t : S} {X Y V : Tm S}
  {u v a b f g h m n r w x y : Tm S} {σ : Nat → Tm S} {i k l : Nat}

/-- One contraction at a time. This supports counting individual
    copying events without changing the ambient level. -/
inductive Walk (P : Spec S) (k : Nat) : Tm S → Tm S → Prop
  | id {m : _} : Walk P k m m
  | step {m q n : _} : Walk P k m q → One q n → Mark P k q n → Walk P k m n

theorem Walk.trans (h : Walk P k m n) (v : Walk P k n b) : Walk P k m b := by
  induction v with
  | id => exact h
  | step _ w x i => exact .step i w x

theorem Walk.red (h : Walk P k m n) : Red m n := by
  induction h with
  | id => exact .refl
  | step _ w _ i => exact i.trans w.red

theorem Walk.fits (h : Walk P k m n) : Fits P k m n := by
  induction h with
  | id => exact .same
  | step _ _ w i => exact i.trans w.fits

theorem Walk.sorting (h : Walk P k m n) (x : R P Γ m (sort s)) : R P Γ n (sort s) := by
  induction h with
  | id => exact x
  | step _ _ w i => exact w.sorting i

theorem singleSub (r : One m n) (σ : Nat → Tm S) : One (m.sub σ) (n.sub σ) := by
  induction r generalizing σ with
  | beta => rw [sub_inst]; exact .beta
  | funPos _ i => exact .funPos (i _)
  | arg _ i => exact .arg (i _)
  | ann _ i => exact .ann (i _)
  | body _ i => exact .body (i _)
  | dom _ i => exact .dom (i _)
  | cod _ i => exact .cod (i _)

theorem Walk.move (h : Walk P k m n) (g : Fixes k l σ) : Walk P l (m.sub σ) (n.sub σ) := by
  induction h with
  | id => exact .id
  | step _ t w i => exact .step i (singleSub t _) (w.move g)

theorem Walk.raised (h : Walk P 0 m n) (k : Nat) : Walk P k (up k m) (up k n) := by
  rw [up, up, ren_as_sub, ren_as_sub]
  exact h.move (by intro i; simp)

theorem acceptBefore (h : Walk P k m n) (x : Accept P k n) : Accept P k m := by
  intro l σ V f r
  have v := h.move f
  obtain ⟨_, t, w⟩ := ((Conv.red v.red).symm.trans (.red r)).join
  exact v.fits.trans ((x f t).trans (Fits.same.cut w))

theorem first (r : Red m n) (v : ¬ Fits P k m n) :
    ∃ X Y H, Walk P k m X ∧ Site H X Y ∧ Red Y n ∧ ¬ Mark P k X Y ∧
      ¬ Accept P (k+H.ctx.length) H.ann := by
  obtain ⟨_, _, _, _, s, t, u, x⟩ := DomainDescent.cut (Q := Walk P k m) r .id
    (fun g => v g.fits)
  have y := fun a => x (Walk.step u s.event.one a)
  exact ⟨_, _, _, u, s, t, y, fun a => y (RigidPrefix.mark s a.ready)⟩

end FrontierResearch.PendingDomain
