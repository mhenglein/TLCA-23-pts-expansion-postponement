import FrontierResearch.DependentDomainRename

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

/-- Change the subject under the new declarations. On a lambda use
    the product induction twice, once for the new annotation and once
    with the actual output of the body induction. -/
theorem advance (x : R P Z m T) (w : Rename P F Z Γ ρ) (u : Patch F (m.ren ρ) n) :
    Result P F Γ n (T.ren ρ) := by
  induction x generalizing Γ F ρ n with
  | ax g =>
    cases u with
    | sort => exact ⟨_, .sort, w.valid.sorts g⟩
    | literal r => exact readLiteral w.valid (w.sound (.ax g)) r
    | stop z c => exact readStop w.good (w.sound (.ax g)) z c
  | start g =>
    cases u with
    | var => exact w.get .zero
    | literal r => exact readLiteral w.valid (w.sound (.start g)) r
    | stop z c => exact readStop w.good (w.sound (.start g)) z c
  | wk _ _ i _ =>
    rw [ren_ren] at u ⊢
    exact i w.older u
  | prod x y rule i j =>
    cases u with
    | pi a b =>
      have t := (i w a).sorted
      exact ⟨_, .sort, .prod t (j (w.up x a t) b).sorted rule⟩
    | literal r => exact readLiteral w.valid (w.sound (.prod x y rule)) r
    | stop z c => exact readStop w.good (w.sound (.prod x y rule)) z c
  | abs x y i j =>
    cases u with
    | lam a b =>
      have t := (j w (.pi a (.same _))).sorted
      obtain ⟨_, g⟩ := domain t
      obtain ⟨_, l⟩ := domain y
      obtain ⟨_, r, h⟩ := i (w.up l a g) b
      exact ⟨_, .pi a r, .abs h (j w (.pi a r)).sorted⟩
    | literal r => exact readLiteral w.valid (w.sound (.abs x y)) r
    | stop z c => exact readStop w.good (w.sound (.abs x y)) z c
  | app x y i j =>
    cases u with
    | app f a =>
      obtain ⟨_, l, g⟩ := i w f
      obtain ⟨_, r, h⟩ := j w a
      rw [ren_inst]
      exact Patch.apply w.good l g a h r.conv.symm
    | literal r => exact readLiteral w.valid (w.sound (.app x y)) r
    | stop z c => exact readStop w.good (w.sound (.app x y)) z c
  | reduce _ _ r i =>
    obtain ⟨_, l, g⟩ := i w u
    obtain ⟨_, d, k⟩ := l.project (RangeOk.rigid w.good) (r.ren _)
    exact ⟨_, d, .reduce rfl g k⟩
  | conv bad => cases bad

theorem preserve (w : RangeOk P Γ F) (u : Patch F T U) (x : R P Γ T (sort s)) :
    R P Γ U (sort s) := by
  have e := advance x (identity w (valid x)) (n := U)
  rw [Spines.renId] at e
  exact (e u).sorted


end FrontierResearch.DependentDomain
