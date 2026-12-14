import FrontierResearch.SupplyReturnCofinal

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalReturn (one)
open LambdaInput (Cofinal)
open NormalTelescope (Rules Tel Supply prod skip tail dummy)

/-- Choose any convertible assignment. For Ready no particular
    assignment matters. In the other cases choose a normal one. -/
def Allowed (a A : Tm S) := ∃ T, Conv A T ∧ Safe a T

theorem Allowed.nonLam (v : NonLam a) (T : Tm S) : Allowed a T :=
  ⟨_, .red .refl, .inl (.stop v)⟩

theorem Allowed.ren (h : Allowed a A) (ρ : Nat → Nat) : Allowed (a.ren ρ) (A.ren ρ) := by
  obtain ⟨_, c, t⟩ := h
  exact ⟨_, Spines.convRen c ρ, t.ren ρ⟩

theorem Allowed.retain (h : Allowed a A) (y : R P Γ a T) (v : NF a) (c : Conv T A)
    (u : Cofinal P Γ (pi A B)) : Cofinal P Γ (B.inst a) := by
  obtain ⟨U, e, t⟩ := h
  rcases t with x | w | ⟨_, w⟩
  · exact SupplyReturn.retain (.inl x) y v c u
  · exact SupplyReturn.retain (.inr (.inl w)) (.reduce rfl y (w.normal.down (c.trans e))) v e.symm u
  · exact cofinal w (.reduce rfl y (w.nf.down (c.trans e))) v (u.red (.pi (w.nf.down e) .refl))

/-- Indices grow towards older declarations. With threshold one
    the last actual is unrestricted. -/
def Before (j : Nat) (Z : List (Tm S)) (σ : Nat → Tm S) :=
  ∀ {i A}, Lookup Z i A → j ≤ i → Allowed (σ i) (A.sub σ)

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
  | zero => exact Allowed.nonLam (by intro _ _ eq; cases eq) _
  | succ g =>
    rw [sub_ren_succ]
    exact (h g (Nat.zero_le _)).ren _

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

theorem beginAt (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (n : NF E)
    (d : Supply P Z Γ σ) : Cofinal P Γ ((prod Z E).sub (skip Z σ)) := by
  have p := NormalTelescope.closeProd r z x
  rw [NormalTelescope.closed p]
  intro u w
  cases (z.normalProd n).frozen w
  exact ⟨_, _, .refl, NormalTelescope.anywhere p d.valid⟩

theorem instanceCofinal (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort s)) (n : NF E)
    (d : Supply P Z Γ σ) (h : Before 0 Z σ) : Cofinal P Γ (E.sub σ) := by
  have y := NormalTelescope.dummySort r x
  have c := descend d h (beginAt r z y (.pi .sort (n.ren _)) d)
  unfold dummy at c
  rw [NormalTelescope.arrSub] at c
  have t := c.apply (d.valid.sorts r.ax) .sort (by intro _ _ eq; cases eq)
  rwa [inst_ren_succ] at t

/-- Only one sorting is needed at the end. Join assignments before
    requesting a sorted product, then instantiate the codomain exactly. -/
theorem terminal (y : R P Γ a T) (g : Conv T A) (c : Cofinal P Γ (pi A B)) :
    ∃ U p, Red (B.inst a) U ∧ R P Γ U (sort p) := by
  obtain ⟨_, l, u⟩ := g.join
  obtain ⟨_, _, f, t⟩ := c (.pi u .refl)
  obtain ⟨_, _, rfl, x, b⟩ := f.pi_inv
  obtain ⟨_, z⟩ := codomain t
  exact ⟨_, _, b.sub (single a), instantiate z (.reduce rfl y (l.trans x))⟩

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

end FrontierResearch.SupplyReturn
