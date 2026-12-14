import FrontierResearch.InteriorSupplyTransport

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

def residual (Δ : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :=
  (abs Δ E).sub (skip Δ σ)

theorem contractum (Δ : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :
    (inner Δ σ E).inst (σ Δ.length) = residual Δ σ E := by
  unfold inner residual
  have k : σ Δ.length = skip Δ σ 0 := by simp [skip]
  rw [k, finish]

theorem prescribed (r : Rules P e) (z : Tel P (Δ ++ Ξ))
    (d : Supply P (Δ ++ Ξ) Γ σ) (x : R P (Δ ++ Ξ) E (sort e)) :
    D P Γ (residual Δ σ E) ((prod Δ (sort e)).sub (skip Δ σ)) :=
  transport (Subject.sound (abstracted r z x (z.valid.sorts r.ax))) (earlierMap (d.ordinary z))

theorem permanent (r : Rules P e) (z : Tel P (Δ ++ Ξ))
    (d : Supply P (Δ ++ Ξ) Γ σ) (x : R P (Δ ++ Ξ) E (sort e))
    (h : Lost P Γ (stage Δ σ E)) : NoPrefix P Γ Δ σ (residual Δ σ E) := by
  have k := prescribed r z d x
  have w := youngerMap (d.ordinary z)
  apply noPrefix (younger d) w k
  rintro ⟨_, g, _, y⟩
  obtain ⟨_, l⟩ := ProductHead.someSort y (Subject.reduction (transportFeed (younger d) w k).1 g)
  exact h g _ l

theorem NoPrefix.bare (h : NoPrefix P Γ Δ σ m) : ¬ Recover P Γ m :=
  h (Ξ₁ := Δ) (Ξ₂ := []) (List.append_nil _).symm

theorem NoPrefix.reduced (h : NoPrefix P Γ Δ σ m) (r : Red m n) :
    NoPrefix P Γ Δ σ n := by
  rintro U W eq ⟨_, t, v⟩
  exact h eq ⟨_, (NormalTelescope.feedRed W (skip U σ) r).trans t, v⟩

theorem boundary (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (v : NF E)
    (d : Supply P Z Γ σ) (j : Red (copy Z E) (stage Δ var E)) :
    Recover P (Γ ++ [prod Z E, side Z E (stage Δ var E)]) (probe e Z Γ σ) ↔
      SomeSort P Γ (stage Δ σ E) := by
  have b := probeAt r z x ((ActualIdentity.copied r z x (z.valid.sorts r.ax) v).all j) d j
  rwa [specialize] at b

end FrontierResearch.InteriorSupply
