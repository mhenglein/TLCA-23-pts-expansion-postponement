import FrontierResearch.InteriorSupplyStage

namespace FrontierResearch.InteriorSupply
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel Supply applyConv prod feed closed closedRen closeProd tail)
open BareResult (Bare)
open Uniqueness (Functional)
open VisibleArgument (Matches AtHead)
open NormalReturn (arr)
open HeadCall (CanType)
open ExtraArgument.Fixed (NF)
open Uniqueness (view piParts)
open FreshApplied (Fresh Chain)
open VisibleArgument (Seen)
open Delay (advance)
open SingleChange (SomeSort)
open ActualIdentity (ident Crossing)
open PredicateBinder (delay)
open TwoActual (sample Input)
open ClosedReturn (Lost)
open MarkedStop (Hide)
open PolyReturn (push pushSub pushSucc pushZero point restore)
open DependentRead (maps Trace Steps Images Output substitute Family Allows Event Pass)
open ResidualCall (Source From Mark Site Returns Failure Block Fits Answer Round Change First Through LateFailures Hit Actual)
open HeadFrame (mass)
open NormalTelescope (abs seven sevenNF closeAbs)
open ActualIdentity (Cut copy applyLast old)
open HeadCall (Recover)
open VisibleArgument (Position Suffix Obstruction)
open NormalTelescope (skip finish Blocks wrap)
open ActualIdentity (body hvar uvar useAt)
open DomainDescent (slot Original Located Split)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ Ξ₁ Ξ₂ : List (Tm S)} {e p q s t o : S}
  {A B C L X Y T U V W I E F G M N D₀ J K O R₀ : Tm S}
  {p₀ u v a b c d f g h m n r w x y z : Tm S} {args rest : List (Tm S)}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j k l lo : Nat} {H H₁ H₂ H₃ : Source S} {F₀ G₀ : Tm S → Prop} {K₀ L₀ : Tm S → Tm S}

theorem nfAt (z : Tel P (Δ ++ A :: Ξ)) (v : NF E) :
    NF A ∧ NF (abs Δ E) := by
  induction Δ generalizing E with
  | nil => cases z with | cons _ w _ => exact ⟨w, v⟩
  | cons _ _ i => cases z with | cons h w _ => exact i h (.lam w v)

theorem spineCut (Δ : List (Tm S)) (h : Cut f g) (v : ∀ i, NF (σ i)) :
    Cut (feed Δ σ f) (feed Δ σ g) := by
  induction Δ generalizing σ with
  | nil => exact h
  | cons _ _ i => exact .left (i (fun j => v (j+1))) (v 0)

theorem atSlot (z : Tel P (Δ ++ A :: Ξ)) (v : NF E) :
    Cut (stage (Δ ++ [A]) var E) (stage Δ var E) := by
  obtain ⟨a, b⟩ := nfAt z v
  rw [before, after]
  refine spineCut Δ (.root ?_ ?_) (fun _ => .var)
  · exact NormalTelescope.passiveAt a (fun _ => .var) (by intro _ _ _ _ h; cases h)
  · apply NormalTelescope.passiveAt b
    · rintro (_ | i) <;> exact .var
    · rintro (_ | i) _ _ _ h <;> cases h

theorem packCut (z : Tel P Z) (h : Cut m n) :
    Cut (prod Z m) (prod Z n) := by
  induction z generalizing m n with
  | nil => exact h
  | cons _ a _ i => exact i (.right a h)

theorem sideCut (z : Tel P Z) (v : NF E) (h : Cut m n) :
    Cut (side Z E m) (side Z E n) :=
  .right (z.normalProd v) ((packCut z h).ren _)

theorem splitList (Δ : List (Tm S)) :
    Δ = [] ∨ ∃ Ξ A, Δ = Ξ ++ [A] := by
  induction Δ with
  | nil => exact .inl rfl
  | cons A Δ h =>
    right
    rcases h with rfl | ⟨Ξ, B, rfl⟩
    · exact ⟨[], A, rfl⟩
    · exact ⟨A :: Ξ, B, rfl⟩

end FrontierResearch.InteriorSupply
