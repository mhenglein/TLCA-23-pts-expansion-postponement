import FrontierResearch.DependentDomainAdvance

namespace FrontierResearch.DependentDomain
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

/-- A walk may use different positions in different passes. The
    intermediate types need not be sorted unless the first one is. -/
inductive Walk (F : Tm S → Prop) : Tm S → Tm S → Prop where
  | refl {T : Tm S} : Walk F T T
  | more {T U V : Tm S} : Walk F T U → Patch F U V → Walk F T V

theorem Walk.one (h : Patch F T U) : Walk F T U := .more .refl h

theorem Walk.trans (h : Walk F T U) (g : Walk F U V) : Walk F T V := by
  induction g with
  | refl => exact h
  | more _ q i => exact .more i q

theorem Walk.conv (h : Walk F T U) : Conv T U := by
  induction h with
  | refl => exact .red .refl
  | more _ q i => exact i.trans q.conv

theorem Walk.sorted (h : Walk F T U) (w : RangeOk P Γ F) (x : R P Γ T (sort s)) :
    R P Γ U (sort s) := by
  induction h with
  | refl => exact x
  | more _ q i => exact preserve w q i

theorem Walk.up (h : Walk F T U) : Walk (Raised F) (sh T) (sh U) := by
  induction h with
  | refl => exact .refl
  | more _ q i => exact .more i q.up

theorem Walk.cod (h : Walk (Raised F) T U) (A : Tm S) : Walk F (pi A T) (pi A U) := by
  induction h with
  | refl => exact .refl
  | more _ q i => exact .more i (.pi (.same _) q)

theorem Walk.project (h : Walk F T U) (w : RangeOk P Γ F) (r : Red T X) :
    ∃ Y, Walk F X Y ∧ Red U Y := by
  induction h with
  | refl => exact ⟨_, .refl, r⟩
  | more _ q i =>
    obtain ⟨_, j, t⟩ := i
    obtain ⟨_, p, v⟩ := q.project (RangeOk.rigid w) t
    exact ⟨_, .more j p, v⟩

theorem Walk.product (w : RangeOk P Γ F) (v : Walk F (pi A B) U) (a : Tm S) :
    ∃ D C, Red U (pi D C) ∧ Conv A D ∧ Walk F (B.inst a) (C.inst a) := by
  induction v with
  | refl => exact ⟨_, _, .refl, .red .refl, .refl⟩
  | more _ q i =>
    obtain ⟨_, _, r, d, b⟩ := i
    obtain ⟨_, p, t⟩ := q.project (RangeOk.rigid w) r
    obtain ⟨_, _, l, k, j⟩ := expose w p (.same a)
    exact ⟨_, _, t.trans l, d.trans k, .more b j⟩

theorem Walk.apply (w : RangeOk P Γ F) (v : Walk F (pi A B) U)
    (x : R P Γ f U) (y : R P Γ a Y) (c : Conv Y A) :
    ∃ V, Walk F (B.inst a) V ∧ R P Γ (app f a) V := by
  obtain ⟨_, _, r, d, b⟩ := v.product w a
  exact ⟨_, b, NormalTelescope.applyConv (.reduce rfl x r) y (c.trans d)⟩


end FrontierResearch.DependentDomain
