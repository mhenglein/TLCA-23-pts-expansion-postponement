import FrontierResearch.InteriorSupplyFinal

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

def source (Z : List (Tm S)) (e : S) := Z ++ [prod Z (sort e)]
def spine (Z : List (Tm S)) := feed Z var (var Z.length)
def applied (Z : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) := feed Z σ (abs Z E)

theorem addOld (z : Tel P Z) (n : NF A) (x : R P [] A (sort s)) :
    Tel P (Z ++ [A]) := by
  induction z with
  | nil => exact .cons .nil n x
  | cons _ v y i => exact .cons i v (SingleChange.longer i.valid y)

theorem sourceTel (r : Rules P e) (z : Tel P Z) : Tel P (source Z e) :=
  addOld z (z.normalProd .sort) (closeProd r z (z.valid.sorts r.ax))

theorem spineTyped (r : Rules P e) (z : Tel P Z) : R P (source Z e) (spine Z) (sort e) := by
  have a := closeProd r z (z.valid.sorts r.ax)
  have l := SingleChange.beforeVars a (SingleChange.firstVar a []) Z
  have d := SingleChange.variables z.valid (Tel.nil.valid.extend a)
  exact d.use a (d.valid.vars l)

theorem spineNormal (z : Tel P Z) : NF (spine Z) :=
  ((SingleChange.variables z.valid Tel.nil.valid).neutral Z.length).1

theorem appliedTyped (r : Rules P e) (z : Tel P Z) (d : Supply P Z Γ σ)
    (x : R P Z E (sort e)) : R P Γ (applied Z σ E) (sort e) :=
  d.use (closeProd r z (z.valid.sorts r.ax))
    (NormalTelescope.anywhere (closeAbs r z x (z.valid.sorts r.ax)) d.valid)

theorem appliedHead (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (σ : Nat → Tm S) :
    TwinStream.Head (applied Z σ E) (E.sub σ) := by
  have t := NormalTelescope.headFeed Z σ E
  rw [closed (closeAbs r z x (z.valid.sorts r.ax))] at t
  exact t

end FrontierResearch.Penultimate
