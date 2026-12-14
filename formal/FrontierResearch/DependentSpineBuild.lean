import FrontierResearch.DependentSpineSub

namespace FrontierResearch.DependentSpine
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open LambdaInput (Cofinal)
open NormalTelescope (prod feed skip dummy system)
open NormalReturn (arr)
open SupplyReturn (Raised Suffix Right layer LayerMap)
open SortWitness (NoPi NoSort)
variable {F G : Tm S → Prop} {o h : Nat}
open Uniqueness (Functional view piParts)
open DependentTransport (Matchable)
open DependentDomain (Fit Firm Apart)
open ClosedReturn (Lost)
open Companion (HasOne)
open Demand (Uses)
open TwinStream (Head)
open HeadFrame (mapHead Ready)
variable {J K M N : Nat → Prop} {w : Bool}

theorem Traced.lambda (x : Traced (lam A b)) : Traced b := by
  obtain ⟨_, y⟩ := x
  generalize e : lam A b = m at y
  cases y with
  | @idle w _ _ _ _ _ r _ | @live w _ _ _ _ _ _ _ _ r _ _ =>
    cases w <;> cases e
    exact ⟨_, r⟩
  | _ => cases e

theorem Traced.step (d : WeakHead.Step m n) (x : Traced m) : Traced n := by
  induction d with
  | root =>
    obtain ⟨_, y⟩ := x
    generalize e : app (lam _ _) _ = m at y
    cases y with
    | app p q =>
      cases e
      exact Traced.inst (Traced.lambda ⟨_, p⟩) ⟨_, q⟩
    | @idle w | @live w => cases w <;> cases e
    | _ => cases e
  | left _ i =>
    obtain ⟨_, y⟩ := x
    generalize e : app _ _ = m at y
    cases y with
    | app p q =>
      cases e
      obtain ⟨_, u⟩ := i ⟨_, p⟩
      exact ⟨_, .app u q⟩
    | @idle w | @live w => cases w <;> cases e
    | _ => cases e

theorem Traced.head (d : Head m n) (x : Traced m) : Traced n := by
  induction d with
  | nil => exact x
  | cons h _ i => exact i (x.step h)

theorem lowerReady (x : Ready (sh A)) : Ready A := by
  obtain ⟨_, _, g⟩ := x
  have h := mapHead g (single A)
  rw [← inst, inst_ren_succ] at h
  exact ⟨_, _, h⟩

theorem bindView (d : D P Γ (bind w A b) T) :
    (∃ s, D P Γ A (sort s)) ∧ ∃ U, D P (A :: Γ) b U := by
  cases w
  · change D P Γ (pi A b) T at d
    cases view d with
    | prod u v _ _ => exact ⟨⟨_, u⟩, _, v⟩
  · change D P Γ (lam A b) T at d
    cases view d with
    | abs u v _ => exact ⟨domain v, _, u⟩

theorem Record.ready (x : Record m J) (d : D P Γ m T) (l : Lookup Γ i X) (u : J i) :
    Ready X := by
  induction x generalizing Γ i X T with
  | var | sort => cases u
  | app _ _ m n =>
    cases view d with
    | app g h _ =>
      rcases u with e|a|a
      · exact DirectDemand.required d l (.inl e)
      · exact m g l a
      · exact n h l a
  | idle _ _ _ m n =>
    obtain ⟨⟨_, g⟩, _, h⟩ := bindView d
    rcases u with a|a
    · exact m g l a
    · exact lowerReady (n h (.succ l) a)
  | live _ _ k _ m n p =>
    obtain ⟨⟨_, g⟩, _, h⟩ := bindView d
    rcases u with a|a|a
    · exact m g l a
    · exact lowerReady (n h (.succ l) a)
    · exact p (Subject.reduction g k.red) l a

theorem binding (u : Traced A) (v : Traced b) (d : D P (A :: Γ) b T) (w : Bool) :
    Traced (bind w A b) := by
  obtain ⟨J, x⟩ := u
  obtain ⟨K, y⟩ := v
  by_cases h : K 0
  · obtain ⟨_, _, k⟩ := lowerReady (y.ready d .zero h)
    obtain ⟨_, z⟩ := Traced.head k ⟨_, x⟩
    exact ⟨_, .live x y k z⟩
  exact ⟨_, .idle x y h⟩

theorem trace (d : D P Γ m T) : Traced m := by
  induction m generalizing Γ T with
  | var => exact ⟨_, .var⟩
  | sort => exact ⟨_, .sort⟩
  | app _ _ i j =>
    cases view d with
    | app g h _ =>
      obtain ⟨_, a⟩ := i g
      obtain ⟨_, b⟩ := j h
      exact ⟨_, .app a b⟩
  | pi _ _ i j =>
    cases view d with
    | prod g h _ _ => exact binding (i g) (j h) h false
  | lam _ _ i j =>
    cases view d with
    | abs g h _ =>
      obtain ⟨_, k⟩ := domain h
      exact binding (i k) (j g) g true


end FrontierResearch.DependentSpine
