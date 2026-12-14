import FrontierResearch.DependentSpineFork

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
open FinitePlan (Node)
variable {z : Site P} {x y : Node S}

/-- Walk through terms, permitting the first weak-head product of a
    domain, as in the record. Contexts are extended only at a body. -/
inductive Visit (P : Spec S) : List (Tm S) → Tm S → List (Tm S) → Tm S → Prop where
  | here {Γ : List (Tm S)} {m : Tm S} : Visit P Γ m Γ m
  | left {Γ Δ : List (Tm S)} {f a m : Tm S} :
      Visit P Γ f Δ m → Visit P Γ (app f a) Δ m
  | right {Γ Δ : List (Tm S)} {f a m : Tm S} :
      Visit P Γ a Δ m → Visit P Γ (app f a) Δ m
  | dom {Γ Δ : List (Tm S)} {w : Bool} {A b m : Tm S} :
      Visit P Γ A Δ m → Visit P Γ (bind w A b) Δ m
  | body {Γ Δ : List (Tm S)} {w : Bool} {A b m : Tm S} {s : S} :
      R P Γ A (sort s) → Visit P (A :: Γ) b Δ m → Visit P Γ (bind w A b) Δ m
  | extra {Γ Δ : List (Tm S)} {w : Bool} {A b X Y m : Tm S} {s : S} :
      R P Γ A (sort s) → Head A (pi X Y) → Visit P Γ (pi X Y) Δ m →
      Visit P Γ (bind w A b) Δ m

def At (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  OpenAt P Γ m ∨ (∃ A b, m = lam A b ∧ RuleLoss P Γ A b)
where
  OpenAt (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
    ∃ z : Site P, z.ctx = Γ ∧ m = app z.fn z.arg

theorem Trouble.visit (d : Trouble P Γ m) :
    ∃ Δ b, Visit P Γ m Δ b ∧ At P Δ b := by
  induction d with
  | call h =>
    obtain ⟨_, _, g, v⟩ := h
    exact ⟨_, _, .here, .inl ⟨⟨_, _, _, _, _, g, v⟩, rfl, rfl⟩⟩
  | rule h => exact ⟨_, _, .here, .inr ⟨_, _, rfl, h⟩⟩
  | left _ i => obtain ⟨_, _, l, v⟩ := i; exact ⟨_, _, .left l, v⟩
  | right _ i => obtain ⟨_, _, l, v⟩ := i; exact ⟨_, _, .right l, v⟩
  | dom _ i => obtain ⟨_, _, l, v⟩ := i; exact ⟨_, _, .dom l, v⟩
  | body g _ i => obtain ⟨_, _, l, v⟩ := i; exact ⟨_, _, .body g l, v⟩
  | extra g h _ i => obtain ⟨_, _, l, v⟩ := i; exact ⟨_, _, .extra g h l, v⟩

theorem Visit.grow (d : Visit P Γ m Δ b) : ∃ Ξ, Δ = Ξ ++ Γ := by
  induction d with
  | here => exact ⟨[], rfl⟩
  | left _ i | right _ i | dom _ i | extra _ _ _ i => exact i
  | @body _ _ _ A _ _ _ _ _ i =>
    obtain ⟨Ξ, rfl⟩ := i
    exact ⟨Ξ ++ [A], by simp⟩

def Route (P : Spec S) (x : Node S) (Δ : List (Tm S)) (b : Tm S) :=
  Visit P x.ctx x.term Δ b ∨
    ∃ i T X Y, Lookup x.ctx i T ∧ Head T (pi X Y) ∧ Visit P x.ctx (pi X Y) Δ b

theorem Route.grow (u : Route P x Δ b) : ∃ Ξ, Δ = Ξ ++ x.ctx := by
  rcases u with h | ⟨_, _, _, _, _, _, h⟩
  · exact h.grow
  · exact h.grow

def Missing (P : Spec S) (x : Node S) :=
  Valid P .only x.ctx ∧ D P x.ctx x.term (sort x.level) ∧ ¬ R P x.ctx x.term (sort x.level)

def Persistent (P : Spec S) (x : Node S) :=
  Valid P .only x.ctx ∧ D P x.ctx x.term (sort x.level) ∧
    ∀ {V}, Red x.term V → ¬ R P x.ctx V (sort x.level)

theorem Persistent.missing (h : Persistent P x) : Missing P x := ⟨h.1, h.2.1, h.2.2 .refl⟩

theorem Missing.find (h : Missing P x) :
    ∃ Δ b, Route P x Δ b ∧ At P Δ b := by
  rcases inspectSort h.1 h.2.1 h.2.2 with t|⟨_, _, _, _, l, p, t⟩
  · obtain ⟨_, _, k, v⟩ := t.visit
    exact ⟨_, _, .inl k, v⟩
  · obtain ⟨_, _, k, v⟩ := t.visit
    exact ⟨_, _, .inr ⟨_, _, _, _, l, p, k⟩, v⟩


end FrontierResearch.DependentSpine
