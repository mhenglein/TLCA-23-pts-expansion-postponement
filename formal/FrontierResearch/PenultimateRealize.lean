import FrontierResearch.PenultimateInsert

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

theorem feedEq (k : ∀ i, i < Z.length → τ i = σ i) (f : Tm S) :
    feed Z τ f = feed Z σ f := by
  induction Z generalizing σ τ with
  | nil => rfl
  | cons _ _ ih =>
    rw [feed, feed, k 0 (Nat.zero_lt_succ _)]
    exact congrArg (fun t => app t _) (ih (fun i h => k (i+1) (Nat.succ_lt_succ h)))

theorem specialize (k : Added Z σ τ (abs Z E)) : (spine Z).sub τ = applied Z σ E := by
  rw [spine, NormalTelescope.feedSub, sub, k.2]
  exact feedEq k.1 _

theorem realize (r : Rules P e) (z : Tel P Z) (d : Blocks P Z Γ σ)
    (x : R P Z E (sort e)) (n : NF E) :
    ∃ τ, Blocks P (source Z e) Γ τ ∧ Added Z σ τ (abs Z E) ∧
      (spine Z).sub τ = applied Z σ E := by
  have t := z.valid.sorts r.ax
  obtain ⟨_, h, g⟩ := added z d (closeProd r z t) (z.normalAbs n) (closeAbs r z x t)
  exact ⟨_, h, g, specialize g⟩

/-- The two presentations differ by moving the constant arrow into
    the normal abstraction. Both receive the identical actuals. -/
def left (Z : List (Tm S)) (σ : Nat → Tm S) (e : S) :=
  dummy e (applied Z σ (seven e))

def right (Z : List (Tm S)) (σ : Nat → Tm S) (e : S) :=
  applied Z σ (dummy e (seven e))

def meet (e : S) := dummy e (seven e)

structure Pairing (P : Spec S) (Γ Z : List (Tm S)) (σ : Nat → Tm S) (e : S) : Prop where
  first : R P Γ (applied Z σ (seven e)) (sort e)
  dom : R P Γ (left Z σ e) (sort e)
  actual : R P Γ (right Z σ e) (sort e)
  fst : TwinStream.Head (applied Z σ (seven e)) (seven e)
  snd : TwinStream.Head (right Z σ e) (meet e)
  step : Red (left Z σ e) (meet e)
  normal : NF (meet e)

theorem pair (r : Rules P e) (z : Tel P Z) (d : Supply P Z Γ σ)
    (x : R P Z (seven e) (sort e)) (f : (seven e).sub σ = seven e) :
    Pairing P Γ Z σ e := by
  have a := appliedTyped r z d x
  have t := appliedHead r z x σ
  rw [f] at t
  have k := appliedHead r z (dummySort r x) σ
  unfold dummy at k
  rw [arrSub, f] at k
  exact ⟨a, dummySort r a, appliedTyped r z d (dummySort r x), t, k,
    .pi .refl (t.red.ren _), .pi .sort ((sevenNF _).ren _)⟩

end FrontierResearch.Penultimate
