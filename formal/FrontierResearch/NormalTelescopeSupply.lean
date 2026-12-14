import FrontierResearch.NormalTelescope

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}

/-- Exact R typing of actuals at *convertible* assignments. -/
structure Supply (P : Spec S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  valid : Valid P .only Γ
  nf : ∀ i, i < Z.length → NF (σ i)
  get : ∀ {i A}, Lookup Z i A → ∃ T, R P Γ (σ i) T ∧ Conv T (A.sub σ)

theorem Supply.older (d : Supply P (A :: Z) Γ σ) : Supply P Z Γ (tail σ) where
  valid := d.valid
  nf i x := d.nf (i+1) (Nat.succ_lt_succ x)
  get l := by
    have u := d.get (.succ l)
    rwa [sub_ren] at u

theorem Supply.up (d : Supply P Z Γ σ) (y : R P Γ A (sort s)) :
    Supply P Z (A :: Γ) (fun i => sh (σ i)) where
  valid := d.valid.extend y
  nf i h := (d.nf i h).ren _
  get l := by
    obtain ⟨_, x, c⟩ := d.get l
    have u := Spines.convRen c Nat.succ
    rw [ren_sub] at u
    exact ⟨_, .wk x y, u⟩

theorem Supply.normal (d : Supply P Z Γ σ) (v : NF f) (w : NonLam f) :
    NF (feed Z σ f) ∧ NonLam (feed Z σ f) := by
  induction Z generalizing σ with
  | nil => exact ⟨v, w⟩
  | cons _ _ i =>
    obtain ⟨u, l⟩ := i d.older
    exact ⟨.app u (d.nf 0 (Nat.zero_lt_succ _)) l, by intro _ _ h; cases h⟩

theorem Supply.neutral (d : Supply P Z Γ σ) (i : Nat) :
    NF (feed Z σ (var i)) ∧ NonLam (feed Z σ (var i)) :=
  d.normal .var (by intro _ _ h; cases h)

theorem applyConv (x : R P Γ f (pi A B)) (y : R P Γ a T) (c : Conv T A) :
    R P Γ (app f a) (B.inst a) := by
  obtain ⟨_, l, r⟩ := c.join
  exact .app (.reduce rfl x (.pi r .refl)) (.reduce rfl y l)

theorem Supply.consume (d : Supply P Z Γ σ)
    (x : R P Γ f ((prod Z T).sub (skip Z σ))) : R P Γ (feed Z σ f) (T.sub σ) := by
  induction Z generalizing σ T with
  | nil => exact x
  | cons A Z i =>
    have y := i (T := pi A T) d.older x
    obtain ⟨_, h, c⟩ := d.get .zero
    rw [sub_ren] at c
    rw [sub] at y
    have v := applyConv y h c
    rw [finish] at v
    exact v

theorem Supply.use (d : Supply P Z Γ σ) (g : R P [] (prod Z T) (sort s))
    (x : R P Γ f (prod Z T)) : R P Γ (feed Z σ f) (T.sub σ) :=
  d.consume (by rw [closed g]; exact x)

/-- Every assignment of a spine headed by a variable reduces from the
    exact instance, even if successive domains changed independently. -/
theorem principal (Z : List (Tm S)) (σ : Nat → Tm S)
    (l : Lookup Γ i ((prod Z T).sub (skip Z σ)))
    (d : R P Γ (feed Z σ (var i)) U) : Red (T.sub σ) U := by
  induction Z generalizing σ T U with
  | nil => exact Pair.varInv d l
  | cons A Z ih =>
    obtain ⟨_, _, x, _, w⟩ := Pair.appInv d
    have r := ih (T := pi A T) (tail σ) l x
    obtain ⟨_, _, e, _, u⟩ := r.pi_inv
    cases e
    rw [← finish T σ]
    exact (u.sub (single _)).trans w

theorem principalClosed (g : R P [] (prod Z T) (sort s))
    (l : Lookup Γ i (prod Z T)) (x : R P Γ (feed Z σ (var i)) U) : Red (T.sub σ) U :=
  NormalTelescope.principal Z σ (by rw [closed g]; exact l) x

end FrontierResearch.NormalTelescope
