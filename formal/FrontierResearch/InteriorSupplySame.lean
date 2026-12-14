import FrontierResearch.InteriorSupplySurvive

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
open DomainDescent (slot Original Located Split Head Request Good Safe Shut Inverted)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ Ξ₁ Ξ₂ : List (Tm S)} {e p q s t o : S}
  {A B C L X Y T U V W I E F G M N D₀ J K O R₀ : Tm S}
  {p₀ u v a b c d f g h m n r w x y z : Tm S} {args rest : List (Tm S)}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j k l lo : Nat} {H H₁ H₂ H₃ : Source S} {F₀ G₀ : Tm S → Prop} {K₀ L₀ : Tm S → Tm S}

theorem atHead (r : Rules P e) (z : Tel P (Δ ++ A :: Ξ))
    (x : R P (Δ ++ A :: Ξ) E (sort e)) (v : NF E)
    (j : Red (copy (Δ ++ A :: Ξ) E) (stage (Δ ++ [A]) var E)) :
    Head P (slot Ξ A (abs Δ E)) []
      (side (Δ ++ A :: Ξ) E (stage (Δ ++ [A]) var E))
      (side (Δ ++ A :: Ξ) E (stage Δ var E)) := by
  have p := (ActualIdentity.copied r z x (z.valid.sorts r.ax) v).all j
  apply sideHead _ r z x p
  rw [before, after]
  exact feedHead (.root (slotMap (Δ := Δ) (ResidualCall.reflMap (valid (Subject.sound x))) E)) _ _

def Same (P : Spec S) (e : S) (Δ Ξ : List (Tm S)) (A E X V : Tm S) :=
  let H := slot Ξ A (abs Δ E)
  let Z := Δ ++ A :: Ξ
  Original P e Z E H ∧ Head P H [] X V ∧ Request P H [] X (ident (prod Z E)) ∧
    Inverted P H ∧ Split P e Z H

theorem same (w : Fresh P e) (z : Tel P (Δ ++ A :: Ξ))
    (x : R P (Δ ++ A :: Ξ) (seven e) (sort e))
    (j : Red (copy (Δ ++ A :: Ξ) (seven e)) (stage (Δ ++ [A]) var (seven e)))
    (v : Crossing P e (prod (Δ ++ A :: Ξ) (seven e)) C
      (side (Δ ++ A :: Ξ) (seven e) (stage (Δ ++ [A]) var (seven e)))
      (side (Δ ++ A :: Ξ) (seven e) (stage Δ var (seven e)))) :
    Same P e Δ Ξ A (seven e)
      (side (Δ ++ A :: Ξ) (seven e) (stage (Δ ++ [A]) var (seven e)))
      (side (Δ ++ A :: Ξ) (seven e) (stage Δ var (seven e))) := by
  have o := introduced w.base z x
  have h := atHead w.base z x (sevenNF e) j
  have k := DomainDescent.ask w.base v h
  exact ⟨o, h, k, k.directCall.invert, DomainDescent.split w z o k.directCall⟩

theorem obstruct (h : Survives P Γ Δ σ E A L c) :
    Obstruction P Γ (σ Δ.length) (ann Δ σ A) (inner Δ σ E) := by
  obtain ⟨s, t, _, ⟨_, _, _, p, u, y, l, _, k, _⟩, _⟩ := h
  exact ⟨_, _, _, _, _, s, t, l, y, p, u, k⟩

end FrontierResearch.InteriorSupply
