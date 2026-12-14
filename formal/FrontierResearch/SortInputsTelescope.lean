import FrontierResearch.SortInputsCofinal

namespace FrontierResearch.SortInputs
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
open NormalTelescope (Rules Tel Supply prod skip tail)
open NormalReturn (one start)
open LambdaInput (Cofinal)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p q s t : S}
  {A B X T U V E f g b c a d n z w : Tm S} {σ : Nat → Tm S} {i j : Nat} {l : Nat → Bool}

open NormalTelescope (dummy)
open SupplyReturn (beginAt terminal)

def Admits (a A : Tm S) := LastCall.Admits a A ∨ ∃ T, Conv A T ∧ Fits a T

theorem Admits.nonLam (v : NonLam a) (T : Tm S) : Admits a T :=
  .inl (LastCall.Admits.nonLam v T)

theorem Admits.up (h : Admits a A) : Admits (sh a) (sh A) := by
  rcases h with u | ⟨_, c, w⟩
  · exact .inl (u.ren _)
  exact .inr ⟨_, Spines.convRen c _, w.up⟩

theorem Admits.convert (h : Admits a A) (b : Conv X A) : Admits a X := by
  rcases h with (⟨_, c, w⟩ | ⟨_, c, w⟩) | ⟨_, c, w⟩
  · exact .inl (.inl ⟨_, b.trans c, w⟩)
  · exact .inl (.inr ⟨_, b.trans c, w⟩)
  · exact .inr ⟨_, b.trans c, w⟩

theorem Admits.retain (h : Admits a A) (y : R P Γ a T) (v : NF a) (c : Conv T A)
    (u : Cofinal P Γ (pi A B)) : Cofinal P Γ (B.inst a) := by
  rcases h with x | ⟨_, g, w⟩
  · exact x.retain y v c u
  obtain ⟨_, j, l⟩ := c.join
  obtain ⟨_, t, f⟩ := ((Conv.red l).symm.trans g).join
  exact chainCofinal (.reduce rfl y (j.trans t)) v (w.red f) (u.red (.pi (l.trans t) .refl))

theorem Admits.normal (h : Admits a A) (n : NF A) (x : R P Γ A (sort s))
    (d : R P (A :: Γ) B (sort t)) (b : NF B) (v : NF a) (y : R P Γ a U) (c : Conv U A) :
    ∃ V, Red (B.inst a) V ∧ NF V ∧ R P Γ V (sort t) := by
  rcases h with z | ⟨_, g, w⟩
  · exact z.normal n x d b v y c
  have h := w.red (n.down g.symm)
  have q := Has.reduce rfl y (n.down c)
  exact ⟨_, start one (single a) B, fitsNF (singleOrdinary q v h) (Subject.sound d) b,
    (chainTyped d (chainSingle q h)).sort⟩

def Before (j : Nat) (Z : List (Tm S)) (σ : Nat → Tm S) :=
  ∀ {i A}, Lookup Z i A → j ≤ i → Admits (σ i) (A.sub σ)

theorem Before.older (h : Before j (A :: Z) σ) : Before j Z (tail σ) := by
  intro i U g l
  have t := h (.succ g) (Nat.le.step l)
  rw [sub_ren] at t
  exact t

theorem Before.rest (h : Before 1 (A :: Z) σ) : Before 0 Z (tail σ) := by
  intro i U g _
  have t := h (.succ g) (Nat.succ_le_succ (Nat.zero_le _))
  rw [sub_ren] at t
  exact t

theorem Before.lift (h : Before 0 Z σ) (A : Tm S) : Before 0 (A :: Z) (Tm.lift σ) := by
  intro i U g _
  cases g with
  | zero => exact Admits.nonLam (by intro _ _ eq; cases eq) _
  | succ g =>
    rw [sub_ren_succ]
    exact (h g (Nat.zero_le _)).up

theorem descend (d : Supply P Z Γ σ) (h : Before 0 Z σ)
    (c : Cofinal P Γ ((prod Z E).sub (skip Z σ))) :
    Cofinal P Γ (E.sub σ) := by
  induction Z generalizing E σ with
  | nil => exact c
  | cons A Z ih =>
    have y := ih (E := pi A E) d.older h.older c
    have t := h .zero (Nat.zero_le _)
    obtain ⟨_, x, w⟩ := d.get .zero
    rw [sub_ren] at t w
    rw [sub] at y
    have g := t.retain x (d.nf 0 (Nat.zero_lt_succ _)) w y
    rwa [NormalTelescope.finish] at g

theorem instanceCofinal (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort s)) (n : NF E)
    (d : Supply P Z Γ σ) (h : Before 0 Z σ) : Cofinal P Γ (E.sub σ) := by
  have y := NormalTelescope.dummySort r x
  have c := descend d h (beginAt r z y (.pi .sort (n.ren _)) d)
  unfold dummy at c
  rw [NormalTelescope.arrSub] at c
  have t := c.apply (d.valid.sorts r.ax) .sort (by intro _ _ eq; cases eq)
  rwa [inst_ren_succ] at t

theorem lastFree (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (n : NF E)
    (d : Supply P Z Γ σ) (h : Before 1 Z σ) :
    ∃ U p, Red (E.sub σ) U ∧ R P Γ U (sort p) := by
  have c := beginAt r z x n d
  cases Z with
  | nil => exact c .refl
  | cons A Z =>
    have t := descend d.older h.rest (E := pi A E) c
    obtain ⟨_, y, w⟩ := d.get .zero
    rw [sub_ren] at w
    rw [sub] at t
    have v := terminal y w t
    rwa [NormalTelescope.finish] at v

end FrontierResearch.SortInputs
