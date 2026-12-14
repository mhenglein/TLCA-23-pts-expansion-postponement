import FrontierResearch.DependentSpineLoss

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

/-- The Boolean distinguishes a lambda from a product. -/
def bind (w : Bool) (A b : Tm S) := if w then lam A b else pi A b

inductive Record : Tm S → (Nat → Prop) → Prop where
  | var {i : Nat} : Record (var i) (fun _ => False)
  | sort {s : S} : Record (sort s) (fun _ => False)
  | app {f a : Tm S} {J K : Nat → Prop} : Record f J → Record a K →
      Record (app f a) (fun i => f = var i ∨ J i ∨ K i)
  | idle {w : Bool} {A b : Tm S} {J K : Nat → Prop} :
      Record A J → Record b K → ¬ K 0 →
      Record (bind w A b) (fun i => J i ∨ K (i+1))
  | live {w : Bool} {A b X Y : Tm S} {J K M : Nat → Prop} :
      Record A J → Record b K → Head A (pi X Y) → Record (pi X Y) M →
      Record (bind w A b) (fun i => J i ∨ K (i+1) ∨ M i)

def Traced (m : Tm S) := ∃ J, Record m J

theorem renBind (ρ : Nat → Nat) (w : Bool) (A b : Tm S) :
    (bind w A b).ren ρ = bind w (A.ren ρ) (b.ren (Tm.under ρ)) := by
  cases w <;> rfl

theorem subBind (σ : Nat → Tm S) (w : Bool) (A b : Tm S) :
    (bind w A b).sub σ = bind w (A.sub σ) (b.sub (lift σ)) := by
  cases w <;> rfl

theorem revealRen (h : m.ren ρ = var j) : ∃ i, ρ i = j ∧ m = var i := by
  cases m with
  | var => exact ⟨_, Tm.var.inj h, rfl⟩
  | _ => cases h

theorem throughRen (v : ∀ j, M j → ∃ i, Tm.under ρ i = j ∧ K i)
    (h : M (j+1)) : ∃ i, ρ i = j ∧ K (i+1) := by
  obtain ⟨_|i, e, y⟩ := v _ h
  · cases e
  exact ⟨i, Nat.succ.inj e, y⟩

theorem noZeroRen (v : ∀ j, M j → ∃ i, Tm.under ρ i = j ∧ K i) (u : ¬ K 0) :
    ¬ M 0 := by
  intro h
  obtain ⟨_|i, e, y⟩ := v _ h
  · exact u y
  · cases e

theorem Record.ren (x : Record m J) (ρ : Nat → Nat) :
    ∃ K, Record (m.ren ρ) K ∧ ∀ j, K j → ∃ i, ρ i = j ∧ J i := by
  induction x generalizing ρ with
  | var => exact ⟨_, .var, fun _ h => h.elim⟩
  | sort => exact ⟨_, .sort, fun _ h => h.elim⟩
  | app _ _ u v =>
    obtain ⟨_, a, p⟩ := u ρ
    obtain ⟨_, b, q⟩ := v ρ
    refine ⟨_, .app a b, ?_⟩
    rintro j (h|h|h)
    · obtain ⟨_, r, y⟩ := revealRen h
      exact ⟨_, r, .inl y⟩
    · obtain ⟨_, r, y⟩ := p _ h
      exact ⟨_, r, .inr (.inl y)⟩
    · obtain ⟨_, r, y⟩ := q _ h
      exact ⟨_, r, .inr (.inr y)⟩
  | idle _ _ k u v =>
    obtain ⟨_, a, p⟩ := u ρ
    obtain ⟨_, b, q⟩ := v (Tm.under ρ)
    rw [renBind]
    refine ⟨_, .idle a b (noZeroRen q k), ?_⟩
    rintro j (h|h)
    · obtain ⟨_, r, y⟩ := p _ h
      exact ⟨_, r, .inl y⟩
    · obtain ⟨_, r, y⟩ := throughRen q h
      exact ⟨_, r, .inr y⟩
  | live _ _ d _ u v z =>
    obtain ⟨_, a, p⟩ := u ρ
    obtain ⟨_, b, q⟩ := v (Tm.under ρ)
    obtain ⟨_, c, k⟩ := z ρ
    rw [renBind]
    refine ⟨_, .live a b (d.ren ρ) c, ?_⟩
    rintro j (h|h|h)
    · obtain ⟨_, r, y⟩ := p _ h
      exact ⟨_, r, .inl y⟩
    · obtain ⟨_, r, y⟩ := throughRen q h
      exact ⟨_, r, .inr (.inl y)⟩
    · obtain ⟨_, r, y⟩ := k _ h
      exact ⟨_, r, .inr (.inr y)⟩


end FrontierResearch.DependentSpine
