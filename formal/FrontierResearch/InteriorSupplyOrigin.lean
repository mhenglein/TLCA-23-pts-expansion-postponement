import FrontierResearch.InteriorSupplyRetained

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

theorem slotMap (w : MapTo P .ordinary (Δ ++ A :: Ξ) Γ σ) (E : Tm S) :
    From P (slot Ξ A (abs Δ E)) Γ (ann Δ σ A) (inner Δ σ E) (σ Δ.length) := by
  refine ⟨_, earlierMap w, ?_, ?_, ?_⟩
  · change Red ((A.ren Nat.succ).sub (skip Δ σ)) _
    rw [sub_ren]
    exact .refl
  · change Red (((abs Δ E).ren (under Nat.succ)).sub (lift (skip Δ σ))) _
    rw [sub_ren]
    have k : (fun i => lift (skip Δ σ) (under Nat.succ i)) = lift (tail (skip Δ σ)) := by
      funext i; cases i <;> rfl
    rw [k]
    exact .refl
  · change Red (skip Δ σ 0) _
    simp only [skip, Nat.zero_add]
    exact .refl

theorem introduced (r : Rules P e) (z : Tel P (Δ ++ A :: Ξ))
    (x : R P (Δ ++ A :: Ξ) E (sort e)) :
    Original P e (Δ ++ A :: Ξ) E (slot Ξ A (abs Δ E)) := by
  obtain ⟨_, _, w⟩ := DomainDescent.earlier z
  have t := abstracted (Δ := Δ ++ [A]) (Ξ := Ξ) r
    (by simpa using z) (m := E) (by simpa using x) (T := sort e)
    (by simpa using z.valid.sorts r.ax)
  rw [DomainDescent.absOuter, DomainDescent.prodOuter] at t
  exact ⟨_, _, _, rfl, rfl, applyLast w t⟩

theorem feedHead (u : Head P H Γ m n) (Δ : List (Tm S)) (σ : Nat → Tm S) :
    Head P H Γ (feed Δ σ m) (feed Δ σ n) := by
  induction Δ generalizing σ with
  | nil => exact u
  | cons _ _ i => exact .left (i _)

theorem packHead (u : Head P H Z m n) :
    Head P H [] (prod Z m) (prod Z n) := by
  induction Z generalizing m n with
  | nil => exact u
  | cons _ _ i => exact i (.right u)

theorem sideHead (u : Head P H Z m n) (r : Rules P e)
    (z : Tel P Z) (x : R P Z E (sort e)) (y : R P Z m (sort e)) :
    Head P H [] (side Z E m) (side Z E n) := by
  refine .right ?_
  rw [ren_as_sub, ren_as_sub]
  apply (packHead u).sub (Subject.sound (closeProd r z y))
  have t := Subject.sound (closeProd r z x)
  exact ⟨(valid t).extend t, fun g => by cases g⟩

end FrontierResearch.InteriorSupply
