import FrontierResearch.SingleChangeLocate

namespace FrontierResearch.SingleChange
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open LambdaInput (Cofinal)
open NormalTelescope (prod feed skip dummy system)
open NormalReturn (arr)
open SupplyReturn (Raised Suffix Right layer LayerMap)
open SortWitness (NoPi NoSort)
variable {F G : Tm S → Prop} {o h : Nat}
open NormalTelescope (seven sevenNF sevenFixed ClosedSpecializes)
open ClosedReturn (Lost appendLast)
open DependentDomain (Fit Apart)
variable {lo n : Nat} {W G₀ K D₀ Q : Tm S}
variable {N : Nat}

theorem atEvery (a : Conv Y A) (y : ∃ p, R P Γ Y (sort p)) (w : Ends e n B)
    (h : Lost P (Y :: Γ) B) (r : Red (pi A B) (pi D₀ C))
    (v : R P Γ (pi D₀ C) (sort s)) :
    Ends e n C ∧ Change P Γ D₀ Y C := by
  obtain ⟨_, _, k, l, u⟩ := r.pi_inv
  cases k
  exact ⟨w.red u, ⟨_, v⟩, y, (a.trans (.red l)).symm, lostRed h u⟩

/-- Count the variables before the changed one, the changed variable
    itself and all products that still surround the final seven nodes. -/
def One (P : Spec S) (e : S) (lo : Nat) :=
  ∃ Γ D₀ Y C n, Change P Γ D₀ Y C ∧ Ends e n C ∧ 0 < n ∧
    lo + 2 ≤ Γ.length + 1 + n

theorem AtBoundary.one (w : AtBoundary P e N) (g : lo + 2 ≤ N) : One P e lo := by
  obtain ⟨Z, Γ, σ, A, E, Y, n, _, d, _, _, k, l, y, a, ⟨_, _, r, x⟩, h, t⟩ := w
  have len : N ≤ Γ.length + 1 + n := by
    rcases t with u|⟨_, u, _⟩ <;> omega
  have z := k.applied (Blocks.more d (Classical.choose_spec y) a)
    (by simp only [List.length_cons]; omega)
  obtain ⟨_, _, rfl, _, _⟩ := r.pi_inv
  obtain ⟨v, q⟩ := atEvery a y z h r x
  exact ⟨_, _, _, _, _, q, v, l, Nat.le_trans g len⟩

theorem One.notEP (h : One P e lo) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, w, _⟩ := h
  exact w.notEP

def Marked (P : Spec S) (e : S) (lo : Nat) :=
  ∃ N, lo + 2 ≤ N ∧ AtBoundary P e N

theorem Marked.one (h : Marked P e lo) : One P e lo := by
  obtain ⟨_, l, u⟩ := h
  exact u.one l

theorem force (r : Rules P e) (h : ¬ NormalTelescope.Change P e lo) : Marked P e lo := by
  apply Classical.byContradiction
  intro no
  apply h
  intro Z Γ E σ W z y v d l w c
  exact Classical.byContradiction fun n => no ⟨Γ.length + 2, by omega, start r z d y v w c n⟩

theorem markedUniversal (lo : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Marked system none lo :=
  ⟨fun h => force NormalTelescope.rules (fun u => h (NormalTelescope.sufficient
    (NormalTelescope.anyLength NormalTelescope.rules u))),
    fun d h => d.one.notEP (NormalTelescope.systemEP h)⟩

theorem universal (lo : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ One system none lo :=
  ⟨fun h => ((markedUniversal lo).mp h).one, fun d h => d.notEP (NormalTelescope.systemEP h)⟩

theorem markedSingle (lo : Nat) : (¬ EP Delay.P) ↔ Marked Delay.P () lo :=
  ⟨fun h => force NormalTelescope.starRules (fun u => h (NormalTelescope.starSufficient
    (NormalTelescope.anyLength NormalTelescope.starRules u))),
    fun d => d.one.notEP⟩

theorem single (lo : Nat) : (¬ EP Delay.P) ↔ One Delay.P () lo :=
  ⟨fun h => ((markedSingle lo).mp h).one, One.notEP⟩


end FrontierResearch.SingleChange
