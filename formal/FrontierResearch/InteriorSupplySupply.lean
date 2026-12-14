import FrontierResearch.InteriorSupplyRoute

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

theorem longer (l : Lookup Δ i T) (Ξ : List (Tm S)) : Lookup (Δ ++ Ξ) i T := by
  induction l with
  | zero => exact .zero
  | succ _ ih => exact .succ ih

theorem younger (d : Supply P (Δ ++ Ξ) Γ σ) : Supply P Δ Γ σ where
  valid := d.valid
  nf i h := d.nf i (by rw [List.length_append]; omega)
  get l := d.get (longer l Ξ)

theorem youngerMap (d : MapTo P .ordinary (Δ ++ Ξ) Γ σ) :
    MapTo P .ordinary Δ Γ σ :=
  ⟨d.valid, fun l => d.vars (longer l Ξ)⟩

theorem earlierMap (d : MapTo P .ordinary (Δ ++ Ξ) Γ σ) :
    MapTo P .ordinary Ξ Γ (skip Δ σ) := by
  induction Δ generalizing σ with
  | nil => exact d
  | cons _ _ ih => exact ih (Regular.tail d)

theorem position (Δ : List (Tm S)) (A E : Tm S) (Ξ : List (Tm S)) (σ : Nat → Tm S)
    (K₀ : Tm S → Tm S) :
    ∃ T, Position (Δ ++ A :: Ξ) σ E K₀ Δ.length T (inner Δ σ E)
       (fun m => K₀ (feed Δ σ m)) ∧ T.sub σ = ann Δ σ A := by
  induction Δ generalizing E σ K₀ with
  | nil =>
    refine ⟨_, .here, ?_⟩
    rw [sub_ren]
    rfl
  | cons X Δ ih =>
    obtain ⟨T, y, h⟩ := ih (lam X E) (tail σ) (fun m => K₀ (app m (σ 0)))
    refine ⟨_, .older y, ?_⟩
    rw [sub_ren]
    exact h

theorem suffix (d : Supply P Δ Γ σ) (s : Suffix K₀) :
    Suffix (fun m => K₀ (feed Δ σ m)) := by
  induction Δ generalizing σ K₀ with
  | nil => exact s
  | cons _ _ ih => exact ih d.older (.more s (d.nf 0 (Nat.zero_lt_succ _)))

theorem abstracted (r : Rules P e) (z : Tel P (Δ ++ Ξ))
    (x : R P (Δ ++ Ξ) m T) (t : R P (Δ ++ Ξ) T (sort e)) :
    R P Ξ (abs Δ m) (prod Δ T) := by
  induction Δ generalizing m T with
  | nil => exact x
  | cons _ _ i =>
    cases z with
    | cons w _ p =>
      have y := Has.prod p t (r.rule _)
      exact i w (.abs x y) y

end FrontierResearch.InteriorSupply
