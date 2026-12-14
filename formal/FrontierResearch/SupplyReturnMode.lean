import FrontierResearch.SupplyReturnCut

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Supply tail)

def First (Z : List (Tm S)) (σ : Nat → Tm S) :=
  ∀ {j A}, Lookup Z j A → j+1 = Z.length → Allowed (σ j) (A.sub σ)

theorem First.older (h : First (A :: Z) σ) : First Z (tail σ) := by
  intro j U l e
  have x := h (.succ l) (congrArg Nat.succ e)
  rwa [sub_ren] at x

theorem First.strip (h : First (A :: Z) (lift σ)) : First Z σ := by
  intro j U l e
  have x := h (.succ l) (congrArg Nat.succ e)
  rw [lift, sub_ren_succ] at x
  have w := x.ren Nat.pred
  rwa [Thin.lower, Thin.lower] at w

/-- Two independent ways to shorten the source. The first is uniform
    in all later declarations. The second tests them individually. -/
inductive Mode where
  | hereditary
  | once

def CanStart : Mode → List (Tm S) → (Nat → Tm S) → Prop
  | .hereditary => First
  | .once => Quick

def Run (P : Spec S) : Mode → List (Tm S) → List (Tm S) → (Nat → Tm S) → Prop
  | .hereditary => Engine P
  | .once => LayerMap P

variable {mode : Mode}

theorem CanStart.older (h : CanStart mode (X :: Z) σ)
    (l : 0 < Z.length) (d : Supply P Z [] (tail σ)) : CanStart mode Z (tail σ) := by
  cases mode with
  | hereditary => exact First.older h
  | once => exact Quick.inherit h (fun c => c.cons l d)

theorem CanStart.strip (h : CanStart mode (X :: Z) (lift σ)) (l : 0 < Z.length) :
    CanStart mode Z σ := by
  cases mode with
  | hereditary => exact First.strip h
  | once => exact Quick.inherit h (fun c => c.more l)

theorem runSingle (h : CanStart mode [A] σ) (x : R P [] (σ 0) A)
    (v : NF (σ 0)) (n : NF A) (y : R P [] A (sort s)) :
    Run P mode [A] [] (single (σ 0)) := by
  cases mode with
  | hereditary =>
    have f : First [A] σ := h
    have g := f .zero rfl
    rw [sub_ren, NormalTelescope.closed y] at g
    exact startEngine v x n y g
  | once => exact layerSingle x v n y

theorem Run.next (u : Run P mode Z Δ δ) (x : R P Z E (sort s)) (n : NF E)
    (h : mode = .once → NF (dev (E.sub δ))) :
    ∃ Y, Red (E.sub δ) Y ∧ NF Y ∧ R P Δ Y (sort s) ∧
      Run P mode (E :: Z) (Y :: Δ) (lift δ) := by
  cases mode with
  | hereditary => exact Engine.extend u x n
  | once =>
    have d : LayerMap P Z Δ δ := u
    have v := h rfl
    rw [← layerDev d.nf n] at v
    have b := layerTyped x d
    exact ⟨_, layerRed _ _, v, b, d.extend b⟩

theorem Run.extend (u : Run P mode Z Δ δ) (x : R P Z E (sort s)) (n : NF E)
    (h : CanStart mode (E :: Z) τ) (c : Cut (E :: Z) τ (lift δ)) :
    ∃ Y, Red (E.sub δ) Y ∧ NF Y ∧ R P Δ Y (sort s) ∧
      Run P mode (E :: Z) (Y :: Δ) (lift δ) := by
  apply u.next x n
  rintro rfl
  exact Quick.top h c

theorem Run.subject (h : Run P mode Z Δ δ) (d : R P Z m T) :
    ∃ V U, Red (m.sub δ) V ∧ R P Δ V U := by
  cases mode with
  | hereditary => exact Engine.subject h d
  | once => exact ⟨_, _, layerRed _ _, layerTyped d h⟩

end FrontierResearch.SupplyReturn
