import FrontierResearch.SupplyReturnNormalize
import FrontierResearch.NormalReturnCriterion

namespace FrontierResearch.LastCall
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
open NormalTelescope (Rules Tel Supply prod feed skip tail system)
open NormalReturn (one tr up marked call arr arrRen noPiRen shift start plug reduce markedRen markedRed fire devApp devInst smartDev notLambda)
open SortWitness (NoPi)
open Demand (Uses)
open LambdaInput (Cofinal)
open Delay (advance)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p q s t : S}
  {A B C L X Y T U V W I E f g b c a d m n z w : Tm S}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j o lo : Nat}
  {k l : Nat → Bool}

/-- In last, the codomain may depend on the bound variable. Its
    instances may expose products, with no restriction on their domains. -/
inductive Chain : Tm S → Prop where
  | last {A B : Tm S} : NF A → NoPi A → NF B → NoPi B → Chain (pi A B)
  | leaf {T : Tm S} : NF T → NoPi T → Chain T
  | step {A B : Tm S} : NF A → NoPi A → Chain B → Chain (arr A B)

theorem Chain.normal (h : Chain T) : NF T := by
  induction h with
  | last a _ b _ => exact .pi a b
  | leaf v _ => exact v
  | step v _ _ i => exact .pi v (i.ren _)

theorem Chain.rename (h : Chain T) (ρ : Nat → Nat) : Chain (T.ren ρ) := by
  induction h with
  | last a p b q => exact .last (a.ren _) (noPiRen a p _) (b.ren _) (noPiRen b q _)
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

theorem plain (n : NonLam f) (a : Tm S) : call true f a = app f a := by
  cases f with
  | lam => exact (n rfl).elim
  | _ => rfl

theorem noNewLambda (x : NonLam b) (y : NonLam a) : NonLam (b.inst a) := by
  cases b with
  | var i => cases i with
    | zero => exact y
    | succ => intro _ _ h; cases h
  | lam => exact (x rfl).elim
  | _ => intro _ _ h; cases h

theorem stop (x : D P Γ f (pi X Y)) (y : D P Γ a X)
    (u : NoPi X) (v : NoPi Y) : NonLam (call true f a) := by
  cases f with
  | lam A b =>
    cases Uniqueness.view x with
    | abs d _ c =>
      exact noNewLambda (notLambda (SortWitness.transferPi v (Uniqueness.piParts c).2.symm) d)
        (notLambda u y)
  | _ => intro _ _ h; cases h

end FrontierResearch.LastCall
