import FrontierResearch.SupplyReturnAfter
import FrontierResearch.SupplyReturnEngine

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Supply tail)

/-- Replace only the oldest variable. Values outside the source
    context are irrelevant. -/
structure Cut (Z : List (Tm S)) (σ δ : Nat → Tm S) : Prop where
  last : ∀ j, j+1 = Z.length → δ j = σ j
  fix : ∀ j, j+1 < Z.length → δ j = var j

theorem Cut.cons (h : Cut Z (tail σ) δ) (l : 0 < Z.length)
    (d : Supply P Z [] (tail σ)) : Cut (X :: Z) σ (lift δ) where
  last := by
    rintro (_ | j) b
    · simp only [List.length_cons] at b; omega
    · have g : ∀ (Z : List (Tm S)) i, i+1 = Z.length → ∃ T, Lookup Z i T := by
        intro W
        induction W with
        | nil => intro i q; cases q
        | cons A W k =>
          rintro (_ | i) q
          · exact ⟨_, .zero⟩
          · obtain ⟨_, x⟩ := k i (Nat.succ.inj q)
            exact ⟨_, .succ x⟩
      obtain ⟨_, x⟩ := g Z j (Nat.succ.inj b)
      obtain ⟨_, y, _⟩ := d.get x
      rw [lift, h.last j (Nat.succ.inj b), NormalTelescope.closedRen y]
      rfl
  fix := by
    rintro (_ | i) u
    · rfl
    · rw [lift, h.fix i (Nat.lt_of_succ_lt_succ u)]
      rfl

theorem Cut.more (h : Cut Z σ δ) (l : 0 < Z.length) : Cut (X :: Z) (lift σ) (lift δ) where
  last := by
    rintro (_ | j) b
    · simp only [List.length_cons] at b; omega
    · rw [lift, lift, h.last j (Nat.succ.inj b)]
  fix := by
    rintro (_ | i) u
    · rfl
    · rw [lift, h.fix i (Nat.lt_of_succ_lt_succ u)]
      rfl

def Quick (Z : List (Tm S)) (σ : Nat → Tm S) :=
  ∀ {δ i A}, Cut Z σ δ → Lookup Z i A → NF (dev (A.sub δ))

theorem Quick.inherit (h : Quick (X :: Z) τ)
    (u : ∀ {δ}, Cut Z σ δ → Cut (X :: Z) τ (lift δ)) : Quick Z σ := by
  intro δ i A c g
  have t := h (u c) (.succ g)
  rw [sub_ren_succ, Development.renames] at t
  have w := t.ren Nat.pred
  rwa [Thin.lower] at w

theorem Quick.top (h : Quick (X :: Z) τ) (c : Cut (X :: Z) τ (lift δ)) :
    NF (dev (X.sub δ)) := by
  have t := h c .zero
  rw [sub_ren_succ, Development.renames] at t
  have w := t.ren Nat.pred
  rwa [Thin.lower] at w

theorem layerSingle (x : R P [] a A) (v : NF a) (n : NF A) (y : R P [] A (sort s)) :
    LayerMap P [A] [] (single a) where
  valid := valid x
  nf := singleNF v
  vars l := by
    cases l with
    | zero =>
      rw [layerDev (singleNF v) (n.ren _), sub_ren, NormalTelescope.closed y,
        n.frozen (Par.id _).triangle.red]
      exact x
    | succ g => cases g

end FrontierResearch.SupplyReturn
