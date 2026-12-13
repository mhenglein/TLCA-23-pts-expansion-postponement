import FrontierResearch.GapTerm

namespace FrontierResearch.InertModel
open Tm Regular Root Spines
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)} {ρ τ : Nat → Nat}
  {T A B m n f a : Tm S}

theorem moveH (g : Handles P Γ m T) (h : Future P Γ Δ ρ) :
    Handles P Δ (m.ren ρ) (T.ren ρ) := by
  intro _ r
  obtain ⟨k, q⟩ := Parallel.count r
  have move (j : Nat) (u : Tm S) :
      Delay.advance j (u.ren ρ) = (Delay.advance j u).ren ρ := by
    induction j generalizing u with
    | zero => rfl
    | succ _ ih => rw [Delay.advance, Development.renames, ih]; rfl
  have e := Delay.bound q
  rw [move] at e
  obtain ⟨_,_,p,w,d⟩ := g (Budget.later (Nat.zero_le k) m)
  exact ⟨_,_,e.trans (p.ren ρ), w.ren ρ, h.only d⟩

theorem changeM (g : Handles P Γ m T) (c : Conv m n) : Handles P Γ n T := by
  obtain ⟨_, r, s⟩ := c.join
  exact expandH (GapTerm.stable g r) s

theorem moveN (h : Stuck m) (ρ : Nat → Nat) : Stuck (m.ren ρ) := by
  intro _ _ r
  obtain ⟨_,_,a⟩ := GapTerm.reflect r
  exact h a

theorem changeN (h : Stuck m) (c : Conv m n) : Stuck n := by
  intro _ _ r
  obtain ⟨_, e, u⟩ := (c.trans (.red r)).join
  obtain ⟨_,_,rfl,_⟩ := fromLam u
  exact h e

theorem follow (h : Future P Γ Δ ρ) (k : Future P Δ Ξ τ) : Future P Γ Ξ (τ ∘ ρ) :=
  ⟨k.valid, fun d => by simpa only [ren_ren, Function.comp_def] using k.ordinary (h.ordinary d),
    fun d => by simpa only [ren_ren, Function.comp_def] using k.only (h.only d)⟩

theorem same (v : Valid P .only Γ) : Future P Γ Γ id :=
  ⟨v, by simp only [renId]; exact fun h => h, by simp only [renId]; exact fun h => h⟩

/-- A value and an interpretation of that value *as a type*.
    Even the interpretation of a non-type is defined. Only interpretations
    at inertly sorted representatives will be used by the model. -/
structure Value (S : Type u) where
  tm : Tm S
  mem : (Nat → Nat) → List (Tm S) → Tm S → Prop

variable {v : Value S}

def Value.move (v : Value S) (ρ : Nat → Nat) : Value S :=
  ⟨v.tm.ren ρ, fun τ => v.mem (τ ∘ ρ)⟩

@[simp] theorem Value.twice (v : Value S) (ρ τ : Nat → Nat) :
    (v.move ρ).move τ = v.move (τ ∘ ρ) := by simp only [move, ren_ren]; rfl

@[simp] theorem Value.once (v : Value S) : v.move id = v := by
  simp only [move, renId]; rfl

structure Candidate (P : Spec S) (v : Value S) : Prop where
  handle : ∀ {ρ Δ m}, v.mem ρ Δ m → Handles P Δ m (v.tm.ren ρ)
  neutral : ∀ {ρ Δ m}, Stuck m → Handles P Δ m (v.tm.ren ρ) → v.mem ρ Δ m
  convert : ∀ {ρ Δ m n}, v.mem ρ Δ m → Conv m n → v.mem ρ Δ n
  future : ∀ {ρ Δ m Ξ τ}, v.mem ρ Δ m → Future P Δ Ξ τ → v.mem (τ ∘ ρ) Ξ (m.ren τ)

theorem Candidate.move (h : Candidate P v) (ρ : Nat → Nat) : Candidate P (v.move ρ) where
  handle g := by simp only [Value.move, ren_ren]; exact h.handle g
  neutral n g := by simp only [Value.move, ren_ren] at g; exact h.neutral n g
  convert g c := h.convert g c
  future g e := h.future g e

def full (P : Spec S) (T : Tm S) : Value S := ⟨T, fun ρ Δ m => Handles P Δ m (T.ren ρ)⟩

theorem fullOK (P : Spec S) (T : Tm S) : Candidate P (full P T) where
  handle g := g
  neutral _ g := g
  convert g c := changeM g c
  future g e := by
    intro _ d
    simpa only [full, ren_ren, Function.comp_def] using moveH g e d

theorem fullMove (P : Spec S) (T : Tm S) (ρ : Nat → Nat) :
    (full P T).move ρ = full P (T.ren ρ) := by
  simp only [Value.move, full, ren_ren]; rfl

end FrontierResearch.InertModel
