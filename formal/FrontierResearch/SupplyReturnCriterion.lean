import FrontierResearch.SupplyReturnCritical
import FrontierResearch.SupplyReturnGap

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks)

open HeadCall (CanType)
open SortArgument (five)
open NormalTelescope (seven ClosedSpecializes)

def QuickBody (Z : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :=
  Quick Z σ ∧ ∀ {δ}, Cut Z σ δ → NF (dev (E.sub δ))

def Residual (P : Spec S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) :=
  Critical P Z Γ σ ∧ ¬ Quick Z σ ∧ Gap P Z Γ σ

def HardClosed (P : Spec S) (e : S) :=
  ∀ {Z E σ}, Tel P Z → R P Z E (sort e) → NF E → Supply P Z [] σ →
    2 ≤ Z.length → Critical P Z [] σ → (¬ QuickBody Z σ E) → Gap P Z [] σ →
    ∃ U s, Red (E.sub σ) U ∧ R P [] U (sort s)

def HardFive (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z Γ σ W}, Tel P Z → Blocks P Z (W :: Γ) σ → lo < (W :: Γ).length →
    Residual P Z (W :: Γ) σ →
    CanType P Z (five e) → CanType P (W :: Γ) (five e)

def HardSeven (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z Γ σ W V}, Tel P Z → Blocks P Z (V :: W :: Γ) σ → lo < (V :: W :: Γ).length →
    Residual P Z (V :: W :: Γ) σ →
    R P Z (seven e) (sort e) → CanType P (V :: W :: Γ) (seven e)

theorem closed : ClosedSpecializes P e ↔ HardClosed P e := by
  constructor
  · intro h Z E σ z x n d _ _ _ _; exact h z x n d
  intro h Z E σ z x n d
  suffices ∀ q, Z.length ≤ q → ∃ U s, Red (E.sub σ) U ∧ R P [] U (sort s) from
    this _ (Nat.le_refl _)
  intro q
  induction q generalizing Z E σ with
  | zero =>
    intro l
    exact ⟨_, _, .refl, NormalTelescope.closedShort z (Nat.le.step l) d x⟩
  | succ q j =>
    intro l
    by_cases v : Z.length ≤ 1
    · exact ⟨_, _, .refl, NormalTelescope.closedShort z v d x⟩
    have shorter (mode : Mode) (g : CanStart mode Z σ)
        (body : mode = .once → ∀ {δ}, Cut Z σ δ → NF (dev (E.sub δ))) :
        ∃ U s, Red (E.sub σ) U ∧ R P [] U (sort s) := by
      obtain ⟨_, _, p, u⟩ := peelClosed z d (by omega) g
      obtain ⟨_, r, w, a, _⟩ := p.engine.next x n (fun eq => body eq p.cut)
      rw [← p.size] at l
      obtain ⟨_, _, t, b⟩ := j p.tel a w u (Nat.le_of_succ_le_succ l)
      exact ⟨_, _, (p.suffix r x).trans t, b⟩
    rcases firstOrCritical z (.base d) with g | g
    · exact shorter .hereditary g (by intro e; cases e)
    by_cases q : QuickBody Z σ E
    · exact shorter .once q.1 (fun _ => q.2)
    by_cases y : Covered P Z [] σ
    · exact ⟨_, _, (Par.id _).triangle.red, mixedSorted z d y x n⟩
    exact h z x n d (by omega) g q (gap z d y)

theorem Removal.five {mode : Mode} (b : Removal P mode Z Δ σ δ) (l : 1 < Z.length)
    (x : CanType P Z (five e)) : CanType P Δ (five e) := by
  obtain ⟨_, x⟩ := x
  obtain ⟨_, _, g, v⟩ := b.engine.subject x
  rw [← b.size] at l
  have eq : (SortArgument.five e).sub δ = SortArgument.five e := by
    change lam (sort e) (app ((δ 0).ren Nat.succ) (sort e)) = _
    rw [b.fix _ (Nat.lt_of_succ_lt_succ l)]
    rfl
  rw [eq] at g
  have n : NF (SortArgument.five e) :=
    .lam .sort (.app .var .sort (by intro _ _ h; cases h))
  cases n.frozen g
  exact ⟨_, v⟩

theorem Removal.seven {mode : Mode} (b : Removal P mode Z Δ σ δ) (l : 2 < Z.length)
    (x : R P Z (seven e) (sort e)) : R P Δ (seven e) (sort e) := by
  rw [← b.size] at l
  have eq : (NormalTelescope.seven e).sub δ = NormalTelescope.seven e := by
    change app (δ 0) (lam (sort e) (app ((δ 1).ren Nat.succ) (sort e))) = _
    rw [b.fix 0 (by omega), b.fix 1 (by omega)]
    rfl
  have n := NormalTelescope.sevenNF e
  obtain ⟨_, g, _, v, _⟩ := b.engine.next x n
    (by intro _; rw [eq, n.frozen (Par.id _).triangle.red]; exact n)
  rw [eq] at g
  cases (NormalTelescope.sevenNF e).frozen g
  exact v

end FrontierResearch.SupplyReturn
