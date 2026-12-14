import FrontierResearch.DependentTransportCriterion
import FrontierResearch.DependentTransportReturn

namespace FrontierResearch.ClosedReturn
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

/-- Under a cofinally sorted product the written domain can be
    replaced by any convertible R-sorted declaration. -/
theorem reopen (h : Cofinal P Γ (pi A B)) (x : R P Γ X (sort s)) (c : Conv X A) :
    Cofinal P (X :: Γ) B := by
  intro V r
  obtain ⟨_, l, k⟩ := c.join
  obtain ⟨_, _, d, y⟩ := h (.pi k r)
  obtain ⟨D, C, rfl, t, u⟩ := d.pi_inv
  obtain ⟨_, b⟩ := codomain y
  have m : MapTo P .only (D :: Γ) (X :: Γ) var := by
    refine ⟨(valid x).extend x, ?_⟩
    intro i T g
    rw [sub_id]
    cases g with
    | zero => exact .reduce rfl (.start x) ((l.trans t).ren Nat.succ)
    | succ g => exact .wk ((valid x).vars g) x
  have z := transport b m
  rw [sub_id] at z
  exact ⟨_, _, u, z⟩

/-- Only the empty context is tested. The conclusion ranges over
    finite reduction requests, including reductions under binders. -/
def Closed (P : Spec S) (e : S) :=
  ∀ {Z E σ}, Tel P Z → R P Z E (sort e) → NF E → Supply P Z [] σ →
    Cofinal P [] (E.sub σ)

theorem openAll (r : Rules P e) (h : Closed P e) (z : Tel P Z)
    (b : Blocks P Z Γ σ) (x : R P Z E (sort e)) (n : NF E) :
    Cofinal P Γ (E.sub σ) := by
  induction b generalizing E with
  | base d => exact h z x n d
  | more _ y c j =>
    cases z with
    | cons z a u =>
      exact reopen (j z (.prod u x (r.rule _)) (.pi a n)) y c

theorem necessary (h : EP P) : Closed P e := by
  intro Z E σ z x _ d V r
  have o := Subject.reduction (transport (Subject.sound x) (d.ordinary z)) r
  exact ⟨_, _, .refl, Repair.exactSort (Repair.drop (h _ _ _ o))⟩

theorem sufficient (r : Rules P e) (h : Closed P e) (lo : Nat) :
    DependentTransport.Sorted P e lo := by
  intro Z Γ σ E z b _ _ _ x n
  exact openAll r h z b x n .refl

theorem universal : (∀ (I : Type u) (H : Spec I), EP H) ↔ Closed system none :=
  ⟨fun h => necessary (NormalTelescope.systemEP h), fun h =>
    (DependentTransport.universalSorted 0).mpr (sufficient NormalTelescope.rules h 0)⟩

theorem single : EP Delay.P ↔ Closed Delay.P () :=
  ⟨necessary, fun h =>
    (DependentTransport.singleSorted 0).mpr (sufficient NormalTelescope.starRules h 0)⟩


end FrontierResearch.ClosedReturn
