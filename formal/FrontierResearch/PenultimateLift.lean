import FrontierResearch.PenultimateRealize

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
open NormalTelescope (arrSub check checkRen checkSub)
open NormalReturn (arrRen)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ Ξ₁ Ξ₂ : List (Tm S)} {e p q s t o : S}
  {A B C L X Y T U V W I E F G M N D₀ J K O R₀ : Tm S}
  {p₀ u v a b c d f g h m n r w x y z : Tm S} {args rest : List (Tm S)}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j k l lo : Nat} {H H₁ H₂ H₃ : Source S} {F₀ G₀ : Tm S → Prop} {K₀ L₀ : Tm S → Tm S}

def endWith (Γ : List (Tm S)) (W S₀ : Tm S) (e : S) :=
  sh (check e S₀) :: W :: Γ
def extend (Z : List (Tm S)) (e : S) :=
  endWith Z (dummy e (spine Z)) (spine Z) e
def large (Z : List (Tm S)) (e : S) :=
  endWith (source Z e) (dummy e (spine Z)) (spine Z) e
def target (Γ Z : List (Tm S)) (σ : Nat → Tm S) (e : S) :=
  endWith Γ (right Z σ e) (applied Z σ (seven e)) e

theorem extendTel (r : Rules P e) (z : Tel P Z) (n : NF E) (x : R P Z E (sort e)) :
    Tel P (endWith Z (dummy e E) E e) :=
  .cons (.cons z (.pi .sort (n.ren _)) (dummySort r x))
    ((checkNF e n).ren _) (.wk (checkSorted r x) (dummySort r x))

theorem largeTel (r : Rules P e) (z : Tel P Z) : Tel P (large Z e) :=
  extendTel r (sourceTel r z) (spineNormal z) (spineTyped r z)

theorem largeTyped (r : Rules P e) (z : Tel P Z) :
    R P (large Z e) (seven e) (sort e) := genericSeven r (spineTyped r z)

theorem two (r : Rules P e) (d : Blocks P Z Γ τ) (w : R P Γ W (sort e))
    (x : R P Γ (E.sub τ) (sort e)) (k : Conv W (dummy e (E.sub τ))) :
    Blocks P (endWith Z (dummy e E) E e) (endWith Γ W (E.sub τ) e) (lift (lift τ)) := by
  refine .more (.more d w ?_) (.wk (checkSorted r x) w) ?_
  · unfold dummy; rw [arrSub]; exact k
  · unfold sh
    rw [sub_ren_succ, checkSub]
    exact .red .refl

theorem enlarge (r : Rules P e) (d : Blocks P (source Z e) Γ τ)
    (p : Pairing P Γ Z σ e) (u : (spine Z).sub τ = applied Z σ (seven e)) :
    Blocks P (large Z e) (target Γ Z σ e) (lift (lift τ)) := by
  unfold large target
  rw [← u]
  apply two r d p.actual
  · rw [u]; exact p.first
  · rw [u]
    exact (Conv.red p.snd.red).trans (.symm (.red p.step))

end FrontierResearch.Penultimate
