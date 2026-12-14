import FrontierResearch.InteriorSupply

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

/-- After supplying exactly the older images. The remaining
    arguments are present on the application spine. -/
def stage (Δ : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :=
  feed Δ σ ((abs Δ E).sub (skip Δ σ))

theorem start (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) :
    stage Z var E = copy Z E := by
  unfold stage copy
  rw [closed (closeAbs r z x (z.valid.sorts r.ax))]

theorem done (E : Tm S) : stage [] var E = E := sub_id E

theorem specialize (Δ : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :
    (stage Δ var E).sub σ = stage Δ σ E := by
  unfold stage
  rw [NormalTelescope.feedSub, sub_sub]
  rfl

theorem older (Δ : List (Tm S)) (σ : Nat → Tm S) (A : Tm S) :
    skip (Δ ++ [A]) σ = tail (skip Δ σ) := by
  funext i
  unfold skip NormalTelescope.tail
  simp only [List.length_append, List.length_cons, List.length_nil]
  congr 1
  omega

theorem feedOlder (Δ : List (Tm S)) (σ : Nat → Tm S) (A f : Tm S) :
    feed (Δ ++ [A]) σ f = feed Δ σ (app f (σ Δ.length)) := by
  induction Δ generalizing σ with
  | nil => rfl
  | cons _ _ i => rw [List.cons_append, feed, i]; rfl

def ann (Δ : List (Tm S)) (σ : Nat → Tm S) (A : Tm S) :=
  A.sub (tail (skip Δ σ))

def inner (Δ : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :=
  (abs Δ E).sub (lift (tail (skip Δ σ)))

theorem before (Δ : List (Tm S)) (σ : Nat → Tm S) (A E : Tm S) :
    stage (Δ ++ [A]) σ E =
      feed Δ σ (app (lam (ann Δ σ A) (inner Δ σ E)) (σ Δ.length)) := by
  rw [stage, DomainDescent.absOuter, older, feedOlder]
  rfl

theorem after (Δ : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :
    stage Δ σ E = feed Δ σ ((inner Δ σ E).inst (σ Δ.length)) := by
  unfold stage inner
  have k : σ Δ.length = skip Δ σ 0 := by simp [skip]
  rw [k, finish]

end FrontierResearch.InteriorSupply
