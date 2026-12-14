import FrontierResearch.SupplyReturnMode

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks tail)

variable {mode : Mode}

structure Removal (P : Spec S) (mode : Mode) (Z Δ : List (Tm S)) (σ δ : Nat → Tm S) : Prop where
  size : Δ.length + 1 = Z.length
  tel : Tel P Δ
  engine : Run P mode Z Δ δ
  cut : Cut Z σ δ
  keep : ∀ j, j < Z.length → (δ j).sub σ = σ j

theorem Removal.suffix (h : Removal P mode Z Δ σ δ) (g : Red (X.sub δ) Y)
    (v : R P Z X (sort s)) : Red (X.sub σ) (Y.sub σ) := by
  have q := g.sub σ
  rw [sub_sub, NormalTelescope.scope v _ σ h.keep] at q
  exact q

theorem Removal.cons (h : Removal P mode Z Δ (tail σ) δ)
    (c : Cut (X :: Z) σ (lift δ)) (u : Run P mode (X :: Z) (Y :: Δ) (lift δ))
    (v : NF Y) (y : R P Δ Y (sort s)) :
    Removal P mode (X :: Z) (Y :: Δ) σ (lift δ) where
  size := congrArg Nat.succ h.size
  tel := .cons h.tel v y
  engine := u
  cut := c
  keep := by
    rintro (_ | j) l
    · rfl
    · rw [lift, sub_ren]
      exact h.keep j (Nat.lt_of_succ_lt_succ l)

theorem Removal.more (h : Removal P mode Z Δ σ δ)
    (c : Cut (X :: Z) (lift σ) (lift δ)) (u : Run P mode (X :: Z) (Y :: Δ) (lift δ))
    (v : NF Y) (y : R P Δ Y (sort s)) :
    Removal P mode (X :: Z) (Y :: Δ) (lift σ) (lift δ) where
  size := congrArg Nat.succ h.size
  tel := .cons h.tel v y
  engine := u
  cut := c
  keep := by
    rintro (_ | j) l
    · rfl
    · rw [lift, lift, sub_ren_succ, h.keep j (Nat.lt_of_succ_lt_succ l)]

theorem Removal.fix (h : Removal P mode Z Δ σ δ) (j : Nat) (l : j < Δ.length) : δ j = var j :=
  h.cut.fix j (by rw [← h.size]; exact Nat.succ_lt_succ l)

theorem peelClosed (z : Tel P Z) (d : Supply P Z [] σ) (len : 0 < Z.length)
    (h : CanStart mode Z σ) : ∃ Δ δ, Removal P mode Z Δ σ δ ∧ Supply P Δ [] σ := by
  induction z generalizing σ with
  | nil => cases len
  | @cons Γ A s z n x j =>
    obtain ⟨_, a, c⟩ := d.get .zero
    rw [sub_ren] at c
    cases Γ with
    | nil =>
      rw [NormalTelescope.closed x] at c
      have u := runSingle h (.reduce rfl a (n.down c)) (d.nf 0 (Nat.zero_lt_succ _)) n x
      have f : Cut [A] σ (single (σ 0)) := by
        constructor
        · rintro (_ | i) l
          · rfl
          · simp at l
        · intro i l; simp at l
      refine ⟨[], _, ⟨rfl, .nil, u, f, ?_⟩, d.valid, ?_, ?_⟩
      · rintro (_ | i) l
        · exact NormalTelescope.closed a _
        · cases Nat.lt_of_succ_lt_succ l
      · intro _ p; cases p
      · intro _ _ l; cases l
    | cons _ _ =>
      obtain ⟨Δ, δ, b, g⟩ := j d.older (Nat.zero_lt_succ _) (h.older (Nat.zero_lt_succ _) d.older)
      have cut := b.cut.cons (X := A) (Nat.zero_lt_succ _) d.older
      obtain ⟨Y, r, w, y, u⟩ := b.engine.extend x n h cut
      refine ⟨_, _, b.cons (σ := σ) cut u w y, d.valid, ?_, ?_⟩
      · rintro (_ | i) l
        · exact d.nf 0 (Nat.zero_lt_succ _)
        · exact g.nf i (Nat.lt_of_succ_lt_succ l)
      · intro i T l
        cases l with
        | zero => rw [sub_ren]; exact ⟨_, a, c.trans (.red (b.suffix r x))⟩
        | succ l => rw [sub_ren]; exact g.get l

theorem peel (z : Tel P Z) (d : Blocks P Z Γ σ) (len : Γ.length < Z.length)
    (h : CanStart mode Z σ) : ∃ Δ δ, Removal P mode Z Δ σ δ ∧ Blocks P Δ Γ σ := by
  induction d with
  | base g =>
    obtain ⟨_, _, p, b⟩ := peelClosed z g len h
    exact ⟨_, _, p, .base b⟩
  | @more _ _ _ X _ _ _ a c i =>
    cases z with
    | cons z n x =>
      have shorter := Nat.lt_of_succ_lt_succ len
      have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) shorter
      obtain ⟨_, _, p, b⟩ := i z shorter (h.strip pos)
      have cut := p.cut.more pos (X := X)
      obtain ⟨_, r, w, y, u⟩ := p.engine.extend x n h cut
      exact ⟨_, _, p.more cut u w y, .more b a (c.trans (.red (p.suffix r x)))⟩

end FrontierResearch.SupplyReturn
