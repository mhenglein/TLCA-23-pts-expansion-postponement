import FrontierResearch.DependentTransportLoss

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

open ContextInput (checker prepare fresh)
open ContextStep (underOne tagged)

/-- Check a normal body in a fresh variable-headed application. -/
theorem checked (r : ContextInput.Rules P e) (x : R P Γ (pi A B) (sort s))
    (y : R P (A :: Γ) b B) :
    R P (checker e A B :: Γ) (pi (sh A) (tagged (var 0) (underOne b))) (sort e) := by
  have w := prepare r x
  obtain ⟨_, u⟩ := domain x
  have z := Has.wk u w
  have j : R P (checker e A B :: Γ) (var 0) (checker e (sh A) (underOne B)) := .start w
  have g : R P (sh A :: checker e A B :: Γ) (app (var 1) (var 0)) (pi (underOne B) (sort e)) :=
    fresh z j
  exact .prod z (.app (B := sort e) g (Regular.below y w)) (r.rule _)

theorem checkInst (b a : Tm S) :
    (tagged (var 0) (underOne b)).inst (sh a) =
      app (app (var 0) (sh a)) (sh (b.inst a)) := by
  unfold sh underOne
  rw [ren_inst]
  rfl

theorem checkResult (y : R P (checker e A B :: Γ) (app (app (var 0) (sh a)) b) T) :
    ∃ V, R P (checker e A B :: Γ) b V ∧ Red (sh (B.inst a)) V := by
  obtain ⟨_, _, g, v, _⟩ := Pair.appInv y
  obtain ⟨_, _, f, _, r⟩ := Pair.appInv g
  have k : Red (sh (checker e A B)) _ := Pair.varInv f .zero
  obtain ⟨_, _, eq, _, c⟩ := k.pi_inv
  cases eq
  have q := (c.sub (single (sh a))).trans r
  obtain ⟨_, _, eq, l, _⟩ := q.pi_inv
  cases eq
  refine ⟨_, v, ?_⟩
  unfold sh
  rw [ren_inst]
  exact l

theorem checkNormal (v : Valid P .only Γ) (p : NF a)
    (h : Reaches P (checker e A B :: Γ) ((tagged (var 0) (underOne b)).inst (sh a)))
    (l : Red (B.inst a) X) (n : NF X) :
    ∃ U, Red (b.inst a) U ∧ NF U ∧ R P Γ U X := by
  rw [checkInst] at h
  obtain ⟨_, _, r, q, g⟩ := h
  obtain ⟨_, _, rfl, k, j⟩ := ContextForce.rigid r
  cases (p.ren Nat.succ).frozen k
  obtain ⟨_, w, z⟩ := checkResult g
  have u := Thin.drop v w j
  have t := j.ren Nat.pred
  have m := z.ren Nat.pred
  rw [Thin.lower] at t m
  cases q with
  | app _ d _ =>
    exact ⟨_, t, d.ren _, .reduce rfl u (n.down ((Conv.red m).symm.trans (.red l)))⟩


end FrontierResearch.DependentTransport
