import FrontierResearch.DependentDomainCriterion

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

open DependentTransport (Matchable)
open SupplyReturn (singleNF layerDev layerRed layerTyped)

theorem fixed (n : NF m) : dev m = m := n.frozen (Par.id _).triangle.red

/-- Two rounds on the very first call never require an assignment
    comparison beyond normality of the domain. -/
theorem firstCall (u : NF f) (v : NF a) (x : R P [] (app f a) T) :
    Matchable P [] (dev (dev (app f a))) T := by
  by_cases h : ∃ A b, f = lam A b
  · obtain ⟨A, b, rfl⟩ := h
    cases u with
    | lam m n =>
      obtain ⟨L, C, g, y, r⟩ := Pair.appInv x
      obtain ⟨_, _, k, z, _⟩ := Repair.generation g
      obtain ⟨X, Y, eq, e, d⟩ := k.pi_inv
      obtain ⟨hx, hy⟩ := Tm.pi.inj eq
      subst X Y
      have vA := m.frozen e
      subst L
      have j := singleNF v
      have l : LayerMap P [A] [] (Tm.single a) := by
        refine ⟨valid y, j, ?_⟩
        intro i U q
        cases q with
        | zero => rw [layerDev j (m.ren _), ← inst, inst_ren_succ, fixed m]; exact y
        | succ q => cases q
      have t := layerTyped z l
      rw [layerDev j n] at t
      change Matchable P [] (dev ((dev b).inst (dev a))) T
      rw [fixed n, fixed v]
      exact ⟨_, t, (Conv.red (layerRed _ _)).symm.trans
        (.red ((d.sub (Tm.single a)).trans r))⟩
  · have p : NonLam f := fun e => h ⟨_, _, e⟩
    have m : NF (app f a) := .app u v p
    rw [fixed m]
    rw [fixed m]
    exact .exact x

/-- A later application under another argument. The first complete
    development leaves the outer application in place. The second
    contracts it precisely when the new function is a lambda. -/
theorem laterCall (v : NF a) (w : NonLam f) (x : R P [] (app f a) T)
    (u : ∀ {U}, R P [] f U → Matchable P [] (dev (dev f)) U)
    (q : ∀ {A b}, dev f = lam A b → Fit P [] a (dev A)) :
    Matchable P [] (dev (dev (app f a))) T := by
  obtain ⟨L, C, g, y, r⟩ := Pair.appInv x
  have h := u g
  rw [NormalReturn.devApp w, fixed v]
  by_cases d : ∃ A b, dev f = lam A b
  · obtain ⟨A, b, k⟩ := d
    obtain ⟨_, j, p⟩ := q k
    rw [k] at h ⊢
    obtain ⟨_, t, c⟩ := h
    change R P [] (lam (dev A) (dev b)) _ at t
    obtain ⟨_, _, e, z, _⟩ := Repair.generation t
    have l := (Uniqueness.piParts ((Conv.red e).trans c)).2
    obtain ⟨_, o, i⟩ := replace (range _ _) j p z
    change Matchable P [] ((dev b).inst (dev a)) _
    rw [fixed v]
    exact ⟨_, i, o.conv.symm.trans ((convSub l (Tm.single a)).trans (.red r))⟩
  · have t : NonLam (dev f) := fun e => d ⟨_, _, e⟩
    rw [NormalReturn.devApp t, fixed v]
    exact (h.call (.exact y)).project r


end FrontierResearch.DependentDomain
