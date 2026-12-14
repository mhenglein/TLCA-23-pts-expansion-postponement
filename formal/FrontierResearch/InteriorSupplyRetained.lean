import FrontierResearch.InteriorSupplyPermanent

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

def redex (A b a : Tm S) := app (lam A b) a

/-- All surviving reducts retain the head redex and every
    argument. Only its annotation and body may change. -/
theorem retained (d : Supply P Δ Γ σ) (v : NF a)
    (t : Red (feed Δ σ (redex A b a)) n)
    (u : ¬ Red (feed Δ σ (b.inst a)) n) :
    ∃ L c, Red A L ∧ Red b c ∧ n = feed Δ σ (redex L c a) := by
  induction Δ generalizing σ n with
  | nil =>
    obtain ⟨_, _, p, q, y⟩ := Root.fromApp t
    cases v.frozen q
    obtain ⟨_, c, rfl, k, l⟩ := Root.fromLam p
    rcases y with rfl | ⟨_, _, e, h⟩
    · exact ⟨_, _, k, l, rfl⟩
    · cases e
      exact (u ((l.sub (single a)).trans h)).elim
  | cons X Δ ih =>
    obtain ⟨g, _, p, q, y⟩ := Root.fromApp t
    cases (d.nf 0 (Nat.zero_lt_succ _)).frozen q
    rcases y with rfl | ⟨_, _, e, h⟩
    · obtain ⟨_, _, k, l, rfl⟩ := ih d.older p (fun w => u (.app w .refl))
      exact ⟨_, _, k, l, rfl⟩
    · obtain ⟨_, _, _, _, rfl⟩ :=
        ih d.older p (fun w => u ((Red.app w .refl).trans (e ▸ (Red.beta.trans h))))
      cases Δ <;> cases e

theorem remove (x : CanType P Γ (feed Δ σ f)) : CanType P Γ f := by
  induction Δ generalizing σ with
  | nil => exact x
  | cons _ _ i =>
    obtain ⟨_, a⟩ := x
    obtain ⟨_, _, h, _⟩ := Pair.appInv a
    exact i ⟨_, h⟩

end FrontierResearch.InteriorSupply
