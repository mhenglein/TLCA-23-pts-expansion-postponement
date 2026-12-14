import FrontierResearch.LastCallTelescope

namespace FrontierResearch.LastCall
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules Tel Supply prod skip)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p q s t : S}
  {A X Y T U V E f g b c a d n z w : Tm S} {σ : Nat → Tm S} {i j : Nat} {k l : Nat → Bool}

open NormalTelescope (dummy)
open SupplyReturn (Reaches)

theorem descendNormal (d : Supply P Z Γ σ) (h : Before 0 Z σ)
    (n : NF ((prod Z E).sub (skip Z σ))) (y : R P Γ ((prod Z E).sub (skip Z σ)) (sort s)) :
    Reaches P Γ (E.sub σ) := by
  induction Z generalizing E σ with
  | nil => exact ⟨_, _, .refl, n, y⟩
  | cons A Z j =>
    obtain ⟨_, _, r, nf, u⟩ := j (E := pi A E) d.older h.older n y
    rw [sub] at r
    obtain ⟨X, Y, rfl, a, b⟩ := r.pi_inv
    cases nf with
    | pi nx ny =>
      obtain ⟨_, _, x, t, _⟩ := Pair.form u
      obtain ⟨_, q, c⟩ := d.get .zero
      obtain adm := h .zero (Nat.zero_le _)
      rw [sub_ren] at c adm
      obtain ⟨_, z, w, k⟩ := (show Admits (σ 0) X from by
        rcases adm with ⟨_, p, g⟩ | ⟨_, p, g⟩
        · exact .inl ⟨_, (Conv.red a).symm.trans p, g⟩
        · exact .inr ⟨_, (Conv.red a).symm.trans p, g⟩).normal nx x t ny (d.nf 0 (Nat.zero_lt_succ _)) q
        (c.trans (.red a))
      rw [← NormalTelescope.finish E σ]
      exact ⟨_, _, (b.sub (single _)).trans z, w, k⟩

theorem allNormal (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort s)) (n : NF E)
    (d : Supply P Z Γ σ) (h : Before 0 Z σ) :
    ∃ U, Red (E.sub σ) U ∧ NF U ∧ R P Γ U (sort s) := by
  have b := NormalTelescope.dummySort r x
  have u := NormalTelescope.closeProd r z b
  have y := NormalTelescope.anywhere u d.valid
  have k := z.normalProd (T := dummy e E) (.pi .sort (n.ren _))
  rw [← NormalTelescope.closed u (skip Z σ)] at y k
  obtain ⟨_, _, q, nf, t⟩ := descendNormal d h k y
  unfold dummy at q
  rw [NormalTelescope.arrSub] at q
  obtain ⟨_, V, rfl, l, p⟩ := q.pi_inv
  cases l.fromSort
  cases nf with
  | pi _ v =>
    have f := p.sub (single (sort e))
    rw [← inst, inst_ren_succ] at f
    obtain ⟨_, g⟩ := codomain t
    have j := instantiate g (d.valid.sorts r.ax)
    have w := v.inst (a := sort e) .sort (by intro _ _ z; cases z)
    have a : D P Γ (E.sub σ) (sort s) := transport (Subject.sound x) (d.ordinary z)
    exact ⟨_, f, w, w.retype j (Subject.reduction a f)⟩

/-- The first excluded input still has an exact normal assignment.
    Its specialized declaration does not diverge on all paths. -/
theorem normalLookup (r : Rules P e) (z : Tel P Z) (d : Supply P Z Γ σ)
    (l : Lookup Z i A) (h : Before (i+1) Z σ) :
    ∃ U t, Red (A.sub σ) U ∧ NF U ∧ R P Γ U (sort t) ∧ R P Γ (σ i) U := by
  induction l generalizing σ with
  | zero =>
    cases z with
    | cons z n x =>
      obtain ⟨_, p, v, t⟩ := allNormal r z x n d.older h.rest
      obtain ⟨_, q, c⟩ := d.get .zero
      rw [sub_ren] at c ⊢
      exact ⟨_, _, p, v, t, .reduce rfl q (v.down (c.trans (.red p)))⟩
  | succ l j =>
    cases z with
    | cons z _ _ =>
      rw [sub_ren]
      apply j z d.older
      intro i X g a
      have t := h (.succ g) (Nat.succ_le_succ a)
      rwa [sub_ren] at t

end FrontierResearch.LastCall
