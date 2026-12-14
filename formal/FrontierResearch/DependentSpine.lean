import FrontierResearch.DependentDomainSix
import FrontierResearch.DirectDemand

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

/-- A supported application at which no compatible return is sorted. -/
structure Miss (P : Spec S) (Γ : List (Tm S)) (f a A B : Tm S) : Prop where
  fn : D P Γ f (pi A B)
  arg : D P Γ a A
  left : HasOne P Γ f (pi A B)
  right : HasOne P Γ a A
  bad : ¬ HasOne P Γ (app f a) (B.inst a)

theorem atSort (h : HasOne P Γ m (sort s)) : R P Γ m (sort s) := by
  obtain ⟨_, x, c, _⟩ := h
  exact .reduce rfl x (NF.sort.down c.symm)

theorem redirect (h : HasOne P Γ m T) (q : Conv T U) : HasOne P Γ m U := by
  obtain ⟨_, x, c, y⟩ := h
  exact ⟨_, x, q.symm.trans c, y⟩

theorem sortProduct (d : D P Γ m (pi A B)) : ∃ s, D P Γ (pi A B) (sort s) := by
  rcases regular d with ⟨_, b⟩ | h
  · cases b
  · exact h

theorem Miss.both (v : Miss P Γ f a A B) :
    (∃ X p, R P Γ f X ∧ Conv (pi A B) X ∧ R P Γ X (sort p)) ∧
    (∃ Y s, R P Γ a Y ∧ Conv A Y ∧ R P Γ Y (sort s)) := by
  obtain ⟨_, d⟩ := sortProduct v.fn
  obtain ⟨_, l⟩ := domain d
  exact ⟨Companion.sorted v.left d (.red .refl), Companion.sorted v.right l (.red .refl)⟩

theorem Miss.notEP (v : Miss P Γ f a A B) : ¬ EP P := by
  intro ep
  obtain ⟨_, d⟩ := sortProduct v.fn
  obtain ⟨_, l⟩ := codomain d
  have w := instantiate l v.arg
  obtain ⟨_, r, x⟩ := Repair.drop (ep _ _ _ (.app v.fn v.arg))
  exact v.bad ⟨_, x, .red r, .inr ⟨_, Repair.exactSort (Repair.drop
    (ep _ _ _ (Subject.reduction w r)))⟩⟩

/-- At a lambda, the needed sort can matter separately. -/
structure Clash (P : Spec S) (Γ : List (Tm S)) (b T : Tm S) (s : S) : Prop where
  source : D P Γ b T
  type : D P Γ T (sort s)
  ok : HasOne P Γ b T
  bad : ∀ {U}, R P Γ b U → Conv T U → ¬ R P Γ U (sort s)

theorem Clash.notEP (v : Clash P Γ b T s) : ¬ EP P := by
  intro ep
  obtain ⟨_, r, x⟩ := Repair.drop (ep _ _ _ v.source)
  exact v.bad x (.red r) (Repair.exactSort (Repair.drop
    (ep _ _ _ (Subject.reduction v.type r))))

theorem Clash.alternative (v : Clash P Γ b T s) :
    ∃ U p, R P Γ b U ∧ Conv T U ∧ R P Γ U (sort p) ∧ p ≠ s ∧
      ∀ {V}, Red U V → ∀ {q}, R P Γ V (sort q) → ¬ Firm P V := by
  obtain ⟨U, p, k, c, y⟩ := Companion.sorted v.ok v.type (.red .refl)
  refine ⟨_, _, k, c, y, fun e => v.bad k c (e ▸ y), ?_⟩
  intro V r q z w
  exact v.bad (.reduce rfl k r) (c.trans (.red r)) (w.retype z v.type (c.trans (.red r)).symm)

theorem Clash.notFunctional (v : Clash P Γ b T s) : ¬ Functional P := by
  obtain ⟨_, _, _, _, z, _, u⟩ := v.alternative
  exact fun h => u .refl z (.functional h)


end FrontierResearch.DependentSpine
