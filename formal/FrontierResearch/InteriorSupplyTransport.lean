import FrontierResearch.InteriorSupplySupply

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

theorem reapply (y : D P Γ f (pi A B)) (h : Red f g) (k : CanType P Γ g)
    (r : R P Γ a T) (c : Conv T A) : CanType P Γ (app g a) := by
  obtain ⟨_, m⟩ := k
  obtain ⟨_, _, l, t⟩ := SortPaths.commonDomain (Subject.reduction y h) (Subject.sound m)
  exact ⟨_, applyConv (.reduce rfl m l) r (c.trans (.red t))⟩

/-- A recovered function accepts the same arguments without
    changing them. Its original and new codomains need not agree. -/
theorem transportFeed (d : Supply P Δ Γ σ) (w : MapTo P .ordinary Δ Γ σ)
    (x : D P Γ f ((prod Δ T).sub (skip Δ σ))) :
    D P Γ (feed Δ σ f) (T.sub σ) ∧
    ∀ {g}, Red f g → CanType P Γ g → CanType P Γ (feed Δ σ g) := by
  induction Δ generalizing σ T with
  | nil => exact ⟨x, fun _ t => t⟩
  | cons A Δ ih =>
    obtain ⟨y, recov⟩ := ih (T := pi A T) d.older (Regular.tail w) x
    have a := w.vars .zero
    rw [sub_ren] at a
    rw [sub] at y
    have u := Has.app y a
    rw [finish] at u
    refine ⟨u, ?_⟩
    intro g h k
    obtain ⟨_, r, c⟩ := d.get .zero
    rw [sub_ren] at c
    exact reapply y (NormalTelescope.feedRed Δ (tail σ) h) (recov h k) r c

theorem liftRecovery (d : Supply P Δ Γ σ) (w : MapTo P .ordinary Δ Γ σ)
    (x : D P Γ f ((prod Δ T).sub (skip Δ σ))) (u : Recover P Γ f) :
    Recover P Γ (feed Δ σ f) := by
  obtain ⟨_, k, t⟩ := u
  exact ⟨_, NormalTelescope.feedRed _ _ k, (transportFeed d w x).2 k t⟩

def NoPrefix (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) (f : Tm S) :=
  ∀ {Ξ₁ Ξ₂}, Δ = Ξ₁ ++ Ξ₂ → ¬ Recover P Γ (feed Ξ₂ (skip Ξ₁ σ) f)

theorem noPrefix (d : Supply P Δ Γ σ) (w : MapTo P .ordinary Δ Γ σ)
    (x : D P Γ f ((prod Δ T).sub (skip Δ σ))) (k : ¬ Recover P Γ (feed Δ σ f)) :
    NoPrefix P Γ Δ σ f := by
  induction Δ generalizing σ T with
  | nil =>
    intro U V h
    cases U <;> cases h
    exact k
  | cons A Δ ih =>
    intro U V h
    cases U with
    | nil => cases h; exact k
    | cons _ U =>
      obtain ⟨rfl, eq⟩ := List.cons.inj h
      apply ih (T := pi A T) d.older (Regular.tail w) x _ eq
      intro loss
      obtain ⟨_, t, v⟩ := loss
      have y := (transportFeed (T := pi A T) d.older (Regular.tail w) x).1
      rw [sub] at y
      obtain ⟨_, r, c⟩ := d.get .zero
      rw [sub_ren] at c
      exact k ⟨_, .app t .refl, reapply y t v r c⟩

end FrontierResearch.InteriorSupply
