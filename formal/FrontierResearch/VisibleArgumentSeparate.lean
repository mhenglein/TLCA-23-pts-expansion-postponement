import FrontierResearch.VisibleArgumentWitness

namespace FrontierResearch.VisibleArgument
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e t : S}
  {T U n Y A f g B X a b c : Tm S} {τ : Nat → Tm S} {ρ : Nat → Nat} {i j k l : Nat} {d : Tm S}

open NormalReturn (arr)

theorem Shows.dependent (h : Shows i B) : ¬ Conv (pi A B) (arr X Y) := by
  intro c
  obtain ⟨_, t, l⟩ := h
  obtain ⟨_, k, q⟩ := ((Conv.red (Red.pi (Red.refl (t := A)) t)).symm.trans c).join
  obtain ⟨_, _, rfl, _, z⟩ := k.pi_inv
  obtain ⟨_, _, e, _, u⟩ := q.pi_inv
  cases e
  have j := Thin.through (ρ := id) (τ := fun i => Nat.succ (Nat.pred i)) u
    (by rw [ren_ren, ren_ren]; rfl)
  rw [Spines.renId] at j
  have b := l.red z
  rw [j] at b
  obtain ⟨_, _, _, e, _⟩ := b.pull
  cases e

theorem Shows.excludes (h : Shows i B) (c : Conv (pi A B) U) :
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

theorem Shows.walk (h : Shows i B) (w : DependentDomain.Walk (DependentDomain.endpoints P Γ) T U)
    (c : Conv (pi A B) U) (g : ∃ X Y, U = pi X Y) : ∃ X Y, T = pi X Y := by
  induction w with
  | refl => exact g
  | more w j ih =>
    have t := c.trans j.conv.symm
    obtain ⟨_, _, rfl⟩ := g
    cases j with
    | pi => exact ih t ⟨_, _, rfl⟩
    | stop e _ => exact (h.excludes c e).elim

/-- At a variable, every R assignment comes from its declaration.
    The earlier criterion cannot cross from an application to a genuinely
    dependent product, even via arbitrarily many intermediate patches. -/
theorem separates (v : Family P Γ i A B) (d : Lookup Γ j (pi A B))
    (c : Conv (app f a) (pi A B)) :
    Fits P Γ (var j) (app f a) ∧ ¬ DependentDomain.Fit P Γ (var j) (app f a) := by
  obtain ⟨_, y⟩ := v.typed
  refine ⟨fit v.allowed ((valid y).vars d) c, ?_⟩
  rintro ⟨_, w, x⟩
  have t := Pair.varInv x d
  obtain ⟨_, _, e, _⟩ := t.pi_inv
  obtain ⟨_, _, e⟩ := v.visible.walk w (.red t) ⟨_, _, e⟩
  cases e

end FrontierResearch.VisibleArgument
