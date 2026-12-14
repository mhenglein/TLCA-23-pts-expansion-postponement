import FrontierResearch.SupplyReturnSorted
import FrontierResearch.SupplyReturnResidual

namespace FrontierResearch.DependentTransport
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open SupplyReturn (layer layerDev layerPlug layerMono Reaches Allowed)

/-- An approximate assignment suffices everywhere except when forming
    a product for abstraction. -/
def Matchable (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ U, R P Γ m U ∧ Conv U T

theorem Matchable.exact (x : R P Γ m T) : Matchable P Γ m T :=
  ⟨_, x, .red .refl⟩

theorem Matchable.project (h : Matchable P Γ m T) (r : Red T U) :
    Matchable P Γ m U := by
  obtain ⟨_, x, c⟩ := h
  exact ⟨_, x, c.trans (.red r)⟩

theorem Matchable.normal (h : Matchable P Γ m T) (n : NF T) : R P Γ m T := by
  obtain ⟨_, x, c⟩ := h
  exact .reduce rfl x (n.down c)

theorem Matchable.up (h : Matchable P Γ m T) (x : R P Γ A (sort s)) :
    Matchable P (A :: Γ) (sh m) (sh T) := by
  obtain ⟨U, y, c⟩ := h
  refine ⟨sh U, .wk y x, ?_⟩
  unfold sh
  rw [ren_as_sub, ren_as_sub]
  exact convSub c _

/-- No normality or sorting of either assignment is required. One
    join exposes a product and another matches just the domains. -/
theorem Matchable.call (h : Matchable P Γ f (pi A B)) (v : Matchable P Γ a A) :
    Matchable P Γ (app f a) (B.inst a) := by
  obtain ⟨_, x, c⟩ := h
  obtain ⟨_, y, k⟩ := v
  obtain ⟨_, l, r⟩ := c.join
  obtain ⟨_, _, rfl, u, w⟩ := r.pi_inv
  exact ⟨_, NormalTelescope.applyConv (.reduce rfl x l) y (k.trans (.red u)),
    .symm (.red (w.sub (single a)))⟩

/-- The product formation required to close the abstraction.
    All rules and all convertible assignments are available. -/
def Close (P : Spec S) (Γ : List (Tm S)) (A b T : Tm S) :=
  ∃ U s, R P (A :: Γ) b U ∧ Conv U T ∧ R P Γ (pi A U) (sort s)

theorem Close.typed (h : Close P Γ A b T) :
    Matchable P Γ (lam A b) (pi A T) := by
  obtain ⟨_, _, y, c, x⟩ := h
  exact ⟨_, .abs y x, Uniqueness.piCod _ c⟩

theorem closeNormal (d : R P Γ (pi A T) (sort s))
    (h : Matchable P (A :: Γ) b T) (r : Reaches P (A :: Γ) T) :
    Close P Γ A b T := by
  obtain ⟨_, _, x, y, g⟩ := Pair.form d
  obtain ⟨_, _, p, n, u⟩ := r
  exact ⟨_, _, (h.project p).normal n, .symm (.red p),
    .prod x (n.retype u (Subject.reduction (Subject.sound y) p)) g⟩


end FrontierResearch.DependentTransport
