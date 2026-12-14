import FrontierResearch.DependentSpineRecord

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

def Reports (σ : Nat → Tm S) (M : Nat → Prop) :=
  ∀ i, ∃ J, Record (σ i) J ∧ ∀ j, J j → M j

def plus (M : Nat → Prop) : Nat → Prop
  | 0 => False
  | i+1 => M i

theorem Reports.up (d : Reports σ M) : Reports (lift σ) (plus M) := by
  rintro (_|i)
  · exact ⟨_, .var, fun _ h => h.elim⟩
  obtain ⟨_, g, v⟩ := d i
  obtain ⟨_, w, y⟩ := g.ren Nat.succ
  refine ⟨_, w, ?_⟩
  intro j h
  obtain ⟨_, rfl, t⟩ := y _ h
  exact v _ t

def Pull (σ : Nat → Tm S) (M J K : Nat → Prop) :=
  ∀ j, K j → M j ∨ ∃ i, σ i = var j ∧ J i

theorem atLift (v : Pull (lift σ) (plus M) J K) (k : K (j+1)) :
    M j ∨ ∃ i, σ i = var j ∧ J (i+1) := by
  rcases v _ k with h | ⟨_|i, e, y⟩
  · exact .inl h
  · cases e
  · obtain ⟨_, w, t⟩ := revealRen (ρ := Nat.succ) (m := σ i) e
    cases Nat.succ.inj w
    exact .inr ⟨_, t, y⟩

theorem noZeroSub (v : Pull (lift σ) (plus M) J K) (k : ¬ J 0) : ¬ K 0 := by
  intro a
  rcases v _ a with h | ⟨_|i, e, y⟩
  · cases h
  · exact k y
  · obtain ⟨_, w, _⟩ := revealRen (ρ := Nat.succ) (m := σ i) e
    cases w

theorem revealSub (h : m.sub σ = var j) : ∃ i, σ i = var j ∧ m = var i := by
  cases m with
  | var => exact ⟨_, h, rfl⟩
  | _ => cases h

theorem Record.sub (x : Record m J) (d : Reports σ M) :
    ∃ K, Record (m.sub σ) K ∧ Pull σ M J K := by
  induction x generalizing σ M with
  | @var i =>
    obtain ⟨_, h, u⟩ := d i
    exact ⟨_, h, fun j k => .inl (u j k)⟩
  | sort => exact ⟨_, .sort, fun _ h => h.elim⟩
  | app _ _ u v =>
    obtain ⟨_, a, p⟩ := u d
    obtain ⟨_, b, q⟩ := v d
    refine ⟨_, .app a b, ?_⟩
    rintro j (h|h|h)
    · obtain ⟨_, r, y⟩ := revealSub h
      exact .inr ⟨_, r, .inl y⟩
    · rcases p _ h with z | ⟨_, r, y⟩
      exact .inl z
      exact .inr ⟨_, r, .inr (.inl y)⟩
    · rcases q _ h with z | ⟨_, r, y⟩
      exact .inl z
      exact .inr ⟨_, r, .inr (.inr y)⟩
  | idle _ _ k u v =>
    obtain ⟨_, a, p⟩ := u d
    obtain ⟨_, b, q⟩ := v d.up
    rw [subBind]
    refine ⟨_, .idle a b (noZeroSub q k), ?_⟩
    rintro j (h|h)
    · rcases p _ h with z | ⟨_, r, y⟩
      exact .inl z
      exact .inr ⟨_, r, .inl y⟩
    · rcases atLift q h with z | ⟨_, r, y⟩
      exact .inl z
      exact .inr ⟨_, r, .inr y⟩
  | live _ _ l _ u v z =>
    obtain ⟨_, a, p⟩ := u d
    obtain ⟨_, b, q⟩ := v d.up
    obtain ⟨_, c, k⟩ := z d
    rw [subBind]
    refine ⟨_, .live a b (mapHead l σ) c, ?_⟩
    rintro j (h|h|h)
    · rcases p _ h with g | ⟨_, r, y⟩
      exact .inl g
      exact .inr ⟨_, r, .inl y⟩
    · rcases atLift q h with g | ⟨_, r, y⟩
      exact .inl g
      exact .inr ⟨_, r, .inr (.inl y)⟩
    · rcases k _ h with g | ⟨_, r, y⟩
      exact .inl g
      exact .inr ⟨_, r, .inr (.inr y)⟩

theorem Traced.inst (x : Traced b) (d : Traced a) : Traced (b.inst a) := by
  obtain ⟨_, y⟩ := x
  obtain ⟨_, z⟩ := d
  have t : Reports (single a) (fun _ => True) := by
    rintro (_|i)
    · exact ⟨_, z, fun _ _ => trivial⟩
    · exact ⟨_, .var, fun _ _ => trivial⟩
  obtain ⟨_, w, _⟩ := y.sub t
  exact ⟨_, w⟩


end FrontierResearch.DependentSpine
