import FrontierResearch.InteriorSupplyCut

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

def Along (Z : List (Tm S)) (E X : Tm S) :=
  ∃ Δ Ξ, Z = Δ ++ Ξ ∧ X = side Z E (stage Δ var E) ∧ Red (copy Z E) (stage Δ var E)

def At (Z : List (Tm S)) (E X V : Tm S) :=
  ∃ Δ A Ξ, Z = Δ ++ A :: Ξ ∧ X = side Z E (stage (Δ ++ [A]) var E) ∧
    V = side Z E (stage Δ var E) ∧ Red (copy Z E) (stage (Δ ++ [A]) var E) ∧
    Red (copy Z E) (stage Δ var E)

theorem next (z : Tel P Z) (v : NF E) (h : Along Z E X) (a : Erasing.One X V) :
    At Z E X V := by
  obtain ⟨Δ, Ξ, eq, rfl, t⟩ := h
  rcases splitList Δ with rfl | ⟨Δ, A, rfl⟩
  · rw [done] at a
    have y := z.normalProd v
    exact (ActualIdentity.noStep (.pi y (y.ren _)) a).elim
  rw [List.append_assoc, List.singleton_append] at eq
  have k := atSlot (Δ := Δ) (A := A) (Ξ := Ξ) (eq ▸ z) v
  exact ⟨Δ, A, Ξ, eq, rfl, (sideCut z v k).unique a, t, t.trans k.one.red⟩

theorem along (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (v : NF E)
    (h : Red (old Z E) X) : Along Z E X := by
  have first : Along Z E (old Z E) := by
    refine ⟨Z, [], (List.append_nil _).symm, ?_, ?_⟩ <;> rw [start r z x]
    · rfl
    · exact .refl
  apply Erasing.iterate (G := Along Z E) _ h first
  intro _ _ a g
  obtain ⟨Δ, A, Ξ, eq, _, k, _, p⟩ := next z v g a
  exact ⟨Δ, A :: Ξ, eq, k, p⟩

theorem index (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (v : NF E)
    (h : Red (old Z E) X) (u : Cut X V) : At Z E X V :=
  next z v (along r z x v h) u.one

end FrontierResearch.InteriorSupply
