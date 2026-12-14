import FrontierResearch.PolyReturnSix

namespace FrontierResearch.PolyReturn
open Tm Regular
open NormalReturn (arr)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e t : S}
  {A B L X Y T U f g b c a n : Tm S} {ρ ψ : Nat → Nat} {i j k : Nat} {path : List Bool}

theorem Follows.dependent (h : Follows path B) : ¬ Conv (pi A B) (arr X Y) := by
  intro c
  obtain ⟨_, r, t⟩ := h.conv (Uniqueness.piParts c).2
  exact t.diff (ρ := id) (ψ := fun i => Nat.succ (Nat.pred i)) (by decide)
    (Thin.through r (by rw [ren_ren, ren_ren]; rfl))

theorem Follows.excludes (h : Follows path B) (c : Conv (pi A B) U) :
    ¬ DependentDomain.endpoints P Γ U := by
  intro t
  have k : ¬ SortWitness.NoPi U :=
    fun n => SortWitness.transferPi n c.symm .refl
  cases DependentDomain.range P Γ t with
  | obj _ n => exact k n
  | typ _ g =>
    rcases g with n | ⟨_, _, r, _⟩
    · exact k n
    exact h.dependent (c.trans (.red r))

theorem Follows.walk (h : Follows path B)
    (w : DependentDomain.Walk (DependentDomain.endpoints P Γ) T U)
    (c : Conv (pi A B) U) (g : ∃ X Y, U = pi X Y) : ∃ X Y, T = pi X Y := by
  induction w with
  | refl => exact g
  | more w j ih =>
    have t := c.trans j.conv.symm
    obtain ⟨_, _, rfl⟩ := g
    cases j with
    | pi => exact ih t ⟨_, _, rfl⟩
    | stop e _ => exact (h.excludes c e).elim

theorem lambdaProduct (x : R P Γ (lam L b) T) : ∃ X Y, T = pi X Y := by
  obtain ⟨_, _, k, _⟩ := Repair.generation x
  obtain ⟨_, _, g, _⟩ := k.pi_inv
  exact ⟨_, _, g⟩

theorem apart (h : Follows path B) (c : Conv (app f a) (pi A B)) :
    ¬ DependentDomain.Fit P Γ (lam L b) (app f a) := by
  rintro ⟨_, w, x⟩
  obtain ⟨_, _, g⟩ := h.walk w (c.symm.trans w.conv) (lambdaProduct x)
  cases g

theorem unseen (h : Follows path B) (c : Conv (app f a) (pi A B)) :
    ¬ VisibleArgument.Fits P Γ (lam L b) (app f a) := by
  rintro ⟨U, w, x⟩
  have eq := lambdaProduct x
  have k := c.symm.trans w.conv
  generalize r : app f a = T at w
  cases w with
  | same => obtain ⟨_, _, u⟩ := eq; cases r.trans u
  | family v _ =>
    cases VisibleArgument.allGood P Γ v with
    | last v =>
      obtain ⟨_, r, t⟩ := h.conv (Uniqueness.piParts k).2
      obtain ⟨_, u, g⟩ := v.visible.red r
      cases t.red u <;> cases g
    | more => exact (h.dependent k).elim
  | seen _ v _ _ _ =>
    obtain ⟨_, _, u⟩ := eq
    exact v.noPi _ u
  | cod => cases r

end FrontierResearch.PolyReturn
