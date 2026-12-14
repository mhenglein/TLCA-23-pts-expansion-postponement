import FrontierResearch.NormalReturnCofinal
import FrontierResearch.NeutralSubst

namespace FrontierResearch.NormalReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B T L b m n f g a c : Tm S} {s : S}
  {k l : Nat → Bool} {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat}
open SortWitness (NoPi)
open Demand (Uses)

def arr (A B : Tm S) := pi A (B.ren Nat.succ)

theorem arrRen (A B : Tm S) (ρ : Nat → Nat) :
    (arr A B).ren ρ = arr (A.ren ρ) (B.ren ρ) := by
  simp only [arr, ren, ren_ren]
  rfl

theorem noPiRen (v : NF m) (p : NoPi m) (ρ : Nat → Nat) : NoPi (m.ren ρ) := by
  intro A B d
  have e := (v.ren ρ).frozen d
  cases m with
  | pi => exact p .refl
  | _ => cases e

/-- A normal nonproduct or an independent arrow with normal
    nonproduct domain followed by another such chain. -/
inductive Chain : Tm S → Prop where
  | leaf {T : Tm S} : NF T → NoPi T → Chain T
  | step {A B : Tm S} : NF A → NoPi A → Chain B → Chain (arr A B)

theorem Chain.normal (h : Chain T) : NF T := by
  induction h with
  | leaf v _ => exact v
  | step v _ _ i => exact .pi v (i.ren _)

theorem Chain.rename (h : Chain T) (ρ : Nat → Nat) : Chain (T.ren ρ) := by
  induction h with
  | leaf v p => exact .leaf (v.ren ρ) (noPiRen v p ρ)
  | step v p _ i =>
    rw [arrRen]
    exact .step (v.ren ρ) (noPiRen v p ρ) i

/-- The first domain may itself be a product. Only this first
    parameter is subject to the restriction on occurrences. -/
inductive Fits : Tm S → Tm S → Prop where
  | first {L b T : Tm S} : NF L → (¬ Uses 0 b) → Chain T →
      Fits (lam L b) (arr L T)
  | rest {m T : Tm S} : Chain T → Fits m T

theorem Fits.normal (h : Fits m T) : NF T := by
  cases h with
  | first v _ c => exact .pi v (c.normal.ren _)
  | rest c => exact c.normal

theorem Fits.rename (h : Fits m T) (ρ : Nat → Nat) : Fits (m.ren ρ) (T.ren ρ) := by
  cases h with
  | first v u c =>
    rw [arrRen]
    refine .first (v.ren ρ) ?_ (c.rename ρ)
    intro y
    obtain ⟨_ | i, e, w⟩ := Demand.fromRen y
    · exact u w
    · cases e
  | rest c => exact .rest (c.rename ρ)

theorem Fits.tail (h : Fits f (pi A B)) : ∃ U, B = U.ren Nat.succ ∧ Chain U := by
  cases h with
  | first _ _ c => exact ⟨_, rfl, c⟩
  | rest c =>
    cases c with
    | leaf _ p => exact (p .refl).elim
    | step _ _ z => exact ⟨_, rfl, z⟩

/-- A reducible annotation may prevent exact substitution. Change
    the declaration first, while the codomain is still normal. -/
theorem chainCall (h : Fits f (pi A B)) (srt : R P Γ (pi A B) (sort s))
    (x : R P Γ f (pi A B)) (y : R P Γ a A) :
    R P Γ (call true f a) (B.inst a) := by
  cases f with
  | lam L b =>
    obtain ⟨_, _, w, d, _⟩ := Repair.generation x
    obtain ⟨_, _, e, l, r⟩ := w.pi_inv
    cases e
    cases h with
    | first => exact .reduce rfl (instantiate d y) (r.sub (single a))
    | rest c =>
      cases c with
      | leaf _ p => exact (p .refl).elim
      | step _ p z =>
        obtain ⟨_, t⟩ := domain srt
        obtain ⟨_, q, g⟩ := NeutralSubst.move p t (.red l) d
        have u := (z.normal.ren Nat.succ).down ((Conv.red q).symm.trans (.red r))
        exact instantiate (.reduce rfl g u) y
  | _ => exact .app x y

end FrontierResearch.NormalReturn
