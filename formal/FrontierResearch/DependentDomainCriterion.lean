import FrontierResearch.DependentDomainGap

namespace FrontierResearch.DependentDomain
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

open HeadCall (CanType)
open SortArgument (five)
open NormalTelescope (seven sevenNF fiveFixed sevenFixed)
open SupplyReturn (Residual)
open DependentTransport (First)
variable {lo : Nat}

/-- Keep C090 and C091's restrictions and require escape from
    every finite sequence of the new changes as well. -/
def Five (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z Γ σ W}, Tel P Z → Blocks P Z (W :: Γ) σ → lo < (W :: Γ).length →
    Residual P Z (W :: Γ) σ → First P (W :: Γ) Z σ → Gap P Z (W :: Γ) σ →
    CanType P Z (five e) → CanType P (W :: Γ) (five e)

def Seven (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z Γ σ W V}, Tel P Z → Blocks P Z (V :: W :: Γ) σ → lo < (V :: W :: Γ).length →
    Residual P Z (V :: W :: Γ) σ → First P (V :: W :: Γ) Z σ → Gap P Z (V :: W :: Γ) σ →
    R P Z (seven e) (sort e) → CanType P (V :: W :: Γ) (seven e)

def Sorted (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Z Γ σ E}, Tel P Z → Blocks P Z Γ σ → lo < Γ.length →
    Residual P Z Γ σ → First P Γ Z σ → Gap P Z Γ σ → R P Z E (sort e) → NF E →
    ∃ U s, Red (E.sub σ) U ∧ R P Γ U (sort s)

theorem fiveTest : DependentTransport.Five P e lo ↔ Five P e lo := by
  constructor
  · intro h; exact fun z d l r g _ => h z d l r g
  intro h Z Γ σ W z d l r g x
  by_cases q : Covered P Z (W :: Γ) σ
  · have n : NF (five e) := .lam .sort (.app .var .sort (by intro _ _ j; cases j))
    obtain ⟨_, y⟩ := x
    obtain ⟨_, v, _⟩ := after z d.supply q y n
    rw [fiveFixed d, n.frozen (Par.id _).triangle.red] at v
    exact ⟨_, v⟩
  · exact h z d l r g (gap z d.supply q) x

theorem sevenTest : DependentTransport.Seven P e lo ↔ Seven P e lo := by
  constructor
  · intro h; exact fun z d l r g _ => h z d l r g
  intro h Z Γ σ W V z d l r g x
  by_cases q : Covered P Z (V :: W :: Γ) σ
  · have y := keptSort z d.supply q x (sevenNF e)
    rw [sevenFixed d, (sevenNF e).frozen (Par.id _).triangle.red] at y
    exact ⟨_, y⟩
  · exact h z d l r g (gap z d.supply q) x

theorem sortedTest : DependentTransport.Sorted P e lo ↔ Sorted P e lo := by
  constructor
  · intro h; exact fun z d l r g _ => h z d l r g
  intro h Z Γ σ E z d l r g x n
  by_cases q : Covered P Z Γ σ
  · exact ⟨_, _, (Par.id _).triangle.red, keptSort z d.supply q x n⟩
  · exact h z d l r g (gap z d.supply q) x n

theorem universalFive (lo : Nat) :
    (∀ (I : Type u) (Q : Spec I), EP Q) ↔ Five system none lo :=
  (DependentTransport.universalFive lo).trans fiveTest

theorem singleFive (lo : Nat) : EP Delay.P ↔ Five Delay.P () lo :=
  (DependentTransport.singleFive lo).trans fiveTest

theorem universalSeven (lo : Nat) :
    (∀ (I : Type u) (Q : Spec I), EP Q) ↔ Seven system none lo :=
  (DependentTransport.universalSeven lo).trans sevenTest

theorem singleSeven (lo : Nat) : EP Delay.P ↔ Seven Delay.P () lo :=
  (DependentTransport.singleSeven lo).trans sevenTest

theorem universalSorted (lo : Nat) :
    (∀ (I : Type u) (Q : Spec I), EP Q) ↔ Sorted system none lo :=
  (DependentTransport.universalSorted lo).trans sortedTest

theorem singleSorted (lo : Nat) : EP Delay.P ↔ Sorted Delay.P () lo :=
  (DependentTransport.singleSorted lo).trans sortedTest


end FrontierResearch.DependentDomain
