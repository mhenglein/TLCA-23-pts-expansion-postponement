import FrontierResearch.DependentDomainSupply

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

theorem closedValue (n : NF m) (l : NonLam m) (x : R P [] m T) :
    ∃ s, Red T (sort s) := by
  induction n generalizing T with
  | var =>
    cases Uniqueness.view (Subject.sound x) with
    | varAt v => cases v
  | sort =>
    cases Uniqueness.view (Subject.sound x) with
    | ax _ c => exact ⟨_, NF.sort.down c.symm⟩
  | pi =>
    cases Uniqueness.view (Subject.sound x) with
    | prod _ _ _ c => exact ⟨_, NF.sort.down c.symm⟩
  | lam => exact (l rfl).elim
  | app _ _ p i _ =>
    obtain ⟨_, _, h, _, _⟩ := Pair.appInv x
    obtain ⟨_, r⟩ := i p h
    obtain ⟨_, _, e, _⟩ := r.pi_inv
    cases e

/-- A local variable keeps its declaration. A closed normal lambda
    can be given its introduction product, with its own annotation.
    The only remaining possibility already works at a literal sort. -/
theorem source (d : Blocks P Z Γ σ) (g : Lookup Z i T) :
    (∃ s, R P Γ (σ i) (sort s) ∧ Conv (sort s) (T.sub σ)) ∨
    ∃ U p, R P Γ (σ i) U ∧ R P Γ U (sort p) ∧ Conv U (T.sub σ) ∧
      ((σ i = var i ∧ Lookup Γ i U) ∨
        ∃ A b B, σ i = lam A b ∧ U = pi A B ∧ NF A ∧ R P (A :: Γ) b B) := by
  induction d generalizing i T with
  | @base Z σ d =>
    obtain ⟨_, x, c⟩ := d.get g
    have n := d.nf _ (RequestSupport.lookup g (Nat.le_refl _)).1
    by_cases t : ∃ A b, σ i = lam A b
    · obtain ⟨A, b, r⟩ := t
      rw [r] at x n
      obtain ⟨_, _, k, y, w⟩ := Repair.generation x
      cases n with
      | lam m _ =>
        exact .inr ⟨_, _, by rw [r]; exact .abs y w, w, (Conv.red k).trans c,
          .inr ⟨_, _, _, r, rfl, m, y⟩⟩
    · obtain ⟨_, l⟩ := closedValue n (fun u => t ⟨_, _, u⟩) x
      exact .inl ⟨_, .reduce rfl x l, (Conv.red l).symm.trans c⟩
  | @more _ _ δ _ _ _ _ a c j =>
    cases g with
    | zero =>
      rw [sub_ren_succ]
      exact .inr ⟨_, _, .start a, .wk a a, Spines.convRen c _, .inl ⟨rfl, .zero⟩⟩
    | succ g =>
      rw [sub_ren_succ]
      rcases j g with ⟨_, u, v⟩ | ⟨_, _, x, y, v, l⟩
      · exact .inl ⟨_, .wk u a, Spines.convRen v _⟩
      · refine .inr ⟨_, _, .wk x a, .wk y a, Spines.convRen v _, ?_⟩
        rcases l with ⟨t, r⟩ | ⟨_, _, _, t, rfl, n, z⟩
        · exact .inl ⟨by rw [lift, t]; rfl, .succ r⟩
        · exact .inr ⟨_, _, _, by rw [lift, t]; rfl, rfl, n.ren _, below z a⟩


end FrontierResearch.DependentDomain
