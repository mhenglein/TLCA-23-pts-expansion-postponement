import FrontierResearch.NormalTelescopeBlocks

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)

open HeadCall (CanType)
open SortArgument (five)
variable {W V : Tm S}

def seven (e : S) := app (var 0) (sh (five e))

/-- Only the declarations change. The subject is the same on both sides. -/
def Seven (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z Γ σ W V}, Tel P Z → Blocks P Z (V :: W :: Γ) σ →
    lo < (V :: W :: Γ).length → R P Z (seven e) (sort e) → CanType P (V :: W :: Γ) (seven e)

def Five (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z Γ σ W}, Tel P Z → Blocks P Z (W :: Γ) σ →
    lo < (W :: Γ).length → CanType P Z (five e) → CanType P (W :: Γ) (five e)

theorem sevenNF (e : S) : NF (seven e) :=
  .app .var (.lam .sort (.app .var .sort (by intro _ _ h; cases h))) (by intro _ _ h; cases h)

theorem sevenFixed (d : Blocks P Z (V :: W :: Γ) σ) :
    (seven e).sub σ = seven e := by
  cases d with
  | more d _ _ => cases d; rfl

theorem fiveFixed (d : Blocks P Z (W :: Γ) σ) : (five e).sub σ = five e := by
  cases d; rfl

theorem keepSeven (h : Specializes P e) (lo : Nat) : Seven P e lo := by
  intro Z Γ σ W V z d _ y
  obtain ⟨_, _, a, b⟩ := h z y (sevenNF _) d.supply
  rw [sevenFixed d] at a
  cases (sevenNF _).frozen a
  exact ⟨_, b⟩

theorem keepFive (h : EP P) (lo : Nat) : Five P e lo := by
  rintro Z Γ σ W z d _ ⟨_, x⟩
  have j := transport (Subject.sound x) (d.supply.ordinary z)
  rw [fiveFixed d] at j
  obtain ⟨_, _, y⟩ := Repair.drop (h _ _ _ j)
  exact ⟨_, y⟩

/-- A head exposure with a prescribed codomain. No normalization
    of the instance is required. -/
theorem headFeed (Z : List (Tm S)) (σ : Nat → Tm S) (m : Tm S) :
    TwinStream.Head (feed Z σ ((abs Z m).sub (skip Z σ))) (m.sub σ) := by
  induction Z generalizing σ m with
  | nil => exact .nil
  | cons A Z i =>
    have h := i (tail σ) (lam A m)
    rw [sub] at h
    exact (h.left _).trans (.cons .root (by rw [finish]; exact .nil))

theorem expose (r : Rules P e) (z : Tel P Z) (y : R P Z T (sort e))
    (d : Supply P Z Γ σ) :
    ∃ W, R P Γ W (sort e) ∧ TwinStream.Head W (T.sub σ) := by
  have c := z.valid.sorts r.ax
  have j := closeAbs r z y c
  have h := headFeed Z σ T
  rw [closed j] at h
  exact ⟨_, d.use (closeProd r z c) (anywhere j d.valid), h⟩

/-- A common interface for the five- and seven-node tests. -/
def Change (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z Γ E σ W}, Tel P Z → R P Z E (sort e) → NF E → Blocks P Z Γ σ →
    lo ≤ Γ.length → R P Γ W (sort e) → Conv W (dummy e (E.sub σ)) → CanType P (W :: Γ) (five e)

theorem genericFive (r : Rules P e) (y : R P Z E (sort e)) :
    R P (dummy e E :: Z) (five e) (sh (dummy e E)) := by
  have a := dummySort r y
  have h := Has.start a
  unfold dummy at h
  rw [arrRen] at h
  have u := (valid h).sorts r.ax
  have v := Has.app h u
  rw [inst_ren_succ] at v
  have g := Has.wk a a
  unfold dummy at g
  rw [arrRen] at g
  unfold sh dummy
  rw [arrRen]
  exact .abs (.wk v u) g

theorem changeFive (r : Rules P e) {lo : Nat} (h : Five P e lo) : Change P e lo := by
  intro Z Γ E σ W z y n d hi w c
  have a := dummySort r y
  have t := Tel.cons z (NF.pi NF.sort (n.ren _)) a
  have l : Blocks P (dummy e E :: Z) (W :: Γ) (lift σ) := by
    apply Blocks.more d w
    unfold dummy; rw [arrSub]; exact c
  exact h t l (Nat.succ_le_succ hi) ⟨_, genericFive r y⟩
end FrontierResearch.NormalTelescope
