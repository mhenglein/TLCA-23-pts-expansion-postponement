import FrontierResearch.Penultimate

namespace FrontierResearch.Penultimate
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
open DomainDescent (slot Original Located Split Head Request Good Safe Shut Inverted)
open InteriorSupply (Frontier stage ann inner residual before after redex Survives NoPrefix probe side)
open NormalTelescope (dummy dummySort checkSorted checkNF genericFive genericSeven)
open SortArgument (five)
open NormalTelescope (arrSub)
open NormalReturn (arrRen)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ Ξ₁ Ξ₂ : List (Tm S)} {e p q s t o : S}
  {A B C L X Y T U V W I E F G M N D₀ J K O R₀ : Tm S}
  {p₀ u v a b c d f g h m n r w x y z : Tm S} {args rest : List (Tm S)}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j k l lo : Nat} {H H₁ H₂ H₃ : Source S} {F₀ G₀ : Tm S → Prop} {K₀ L₀ : Tm S → Tm S}

def Added (Z : List (Tm S)) (σ τ : Nat → Tm S) (a : Tm S) :=
  (∀ i, i < Z.length → τ i = σ i) ∧ τ Z.length = a

theorem split (x : R P [] A (sort s)) (g : Lookup (Z ++ [A]) i T) :
    Lookup Z i T ∨ i = Z.length ∧ T = A := by
  induction Z generalizing i T with
  | nil =>
    cases g with
    | zero => exact .inr ⟨rfl, closedRen x _⟩
    | succ k => cases k
  | cons _ _ ih =>
    cases g with
    | zero => exact .inl .zero
    | succ k =>
      rcases ih k with l | ⟨rfl, rfl⟩
      · exact .inl (.succ l)
      · exact .inr ⟨rfl, closedRen x _⟩

theorem within (g : Lookup Z i T) : i < Z.length := by
  induction g with
  | zero => exact Nat.zero_lt_succ _
  | succ _ j => exact Nat.succ_lt_succ j

theorem base (z : Tel P Z) (d : Supply P Z [] σ)
    (x : R P [] A (sort s)) (v : NF a) (p : R P [] a A) (k : Added Z σ τ a) :
    Supply P (Z ++ [A]) [] τ where
  valid := d.valid
  nf i h := by
    by_cases l : i < Z.length
    · rw [k.1 i l]; exact d.nf i l
    · simp at h
      have e : i = Z.length := by omega
      rw [e, k.2]
      exact v
  get g := by
    rcases split x g with l | ⟨eq, e⟩
    · obtain ⟨_, b⟩ := FailedReturn.assigned z.valid l
      rw [k.1 _ (within l), NormalTelescope.scope b τ σ k.1]
      exact d.get l
    · rw [eq, e, k.2, closed x]
      exact ⟨_, p, .red .refl⟩

theorem added (z : Tel P Z) (d : Blocks P Z Γ σ)
    (x : R P [] A (sort s)) (v : NF a) (p : R P [] a A) :
    ∃ τ, Blocks P (Z ++ [A]) Γ τ ∧ Added Z σ τ a := by
  induction d with
  | @base Z σ d =>
    let τ := fun i => if i < Z.length then σ i else a
    have k : Added Z σ τ a := ⟨fun _ h => if_pos h, if_neg (Nat.lt_irrefl _)⟩
    exact ⟨_, .base (base z d x v p k), k⟩
  | more _ y c ih =>
    cases z with
    | cons u _ t =>
      obtain ⟨τ, h, k⟩ := ih u
      refine ⟨lift τ, .more h y ?_, ?_, ?_⟩
      · rwa [NormalTelescope.scope t _ _ k.1]
      · rintro (_ | i) l
        · rfl
        · rw [lift, lift, k.1 i (Nat.lt_of_succ_lt_succ l)]
      · rw [List.length_cons, lift, k.2, closedRen p]

end FrontierResearch.Penultimate
