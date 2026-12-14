import FrontierResearch.FailedReturnSite

namespace FrontierResearch.FailedReturn
open Tm Regular Uniqueness FinitePlan RequestSupport LocalBodies
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A b B m C T f a : Tm S} {i j k n lo : Nat} {p q t : S} {τ : Nat → Nat}

theorem domains (h : NF m) : Domains m := by
  induction h with
  | var | sort => trivial
  | app _ _ _ i j => exact ⟨i, j⟩
  | lam a _ i j | pi a _ i j => exact ⟨a, i, j⟩

/-- An R-typed normal term at function type cannot have a sort or
    product head. A lambda at the head would make the next step a redex. -/
theorem functionTrace (h : NF f) (z : NonLam f) (d : R P Γ f (pi A B)) :
    ∃ T, Trace Γ f T ∧ Red T (pi A B) := by
  induction h generalizing A B with
  | var =>
    cases view (Subject.sound d) with
    | varAt l _ => exact ⟨_, .head l, Pair.varInv d l⟩
  | sort | pi =>
    obtain ⟨_, p', _⟩ := escape (meetsMiss P) d
    obtain ⟨_, bad⟩ := literal p' trivial
    cases bad
  | lam => exact False.elim (z rfl)
  | app _ _ u i _ =>
    obtain ⟨_, _, f', _, r⟩ := Pair.appInv d
    obtain ⟨_, w, g⟩ := i u f'
    exact ⟨_, .arg w g, r⟩

theorem typedTrace (n' : NF (app f a)) (h : Failure P Γ (app f a) C q) :
    ∃ T, Trace Γ (app f a) T ∧ Red T C := by
  cases n' with
  | app u _ z =>
    obtain ⟨_, _, f', _, r⟩ := Pair.appInv h.body
    obtain ⟨_, w, g⟩ := functionTrace u z f'
    exact ⟨_, .arg w g, r⟩

/-- The exact failed assignment is at a lambda in a normal reduct of
    this request. The occurrence may be inside a binder annotation. -/
def Applied (P : Spec S) (Γ : List (Tm S)) (k : Nat) (m : Tm S)
    (Δ : List (Tm S)) (j : Nat) (f a C : Tm S) (q : S) :=
  (∃ v, Red m v ∧ NF v ∧ Site Γ k v Δ j (app f a)) ∧
  ¬ Call j (app f a) ∧ Failure P Δ (app f a) C q

theorem Applied.deep (h : Applied P Γ k m Δ j f a C q) : Γ.length < Δ.length := by
  obtain ⟨⟨_, _, _, s⟩, _⟩ := h
  exact s.depth.1

theorem Applied.traces (h : Applied P Γ k m Δ j f a C q) :
    (∃ T, Trace Δ (app f a) T ∧ Red T C) ∧
    ∀ ⦃T V⦄, Trace Δ (app f a) T → Red T V →
      ∃ U, Red V U ∧ Red C U ∧ Failure P Δ (app f a) U q := by
  obtain ⟨⟨_, _, u, s⟩, _, w⟩ := h
  exact ⟨typedTrace (s.normal u) w, fun _ _ t' r => w.follow t' r⟩

theorem applied {v} (g : Miss P ⟨Γ, v, p⟩) (d : Domains v) (o : Old k v)
    (l : Least P lo n) (e : AtPrefix lo n k Γ) :
    ∃ Δ j f a C q, Site Γ k v Δ j (app f a) ∧ ¬ Call j (app f a) ∧
      Failure P Δ (app f a) C q := by
  obtain ⟨Δ, j, b, C, q, s, z, w⟩ := extract g d o
  have y := s.depth
  have at' : AtPrefix lo n j Δ := by unfold AtPrefix at *; omega
  have out : ¬ Call j b := by
    intro c
    obtain ⟨_, _, _, _, eq, a', r⟩ := w.binder
    obtain ⟨_, v', h⟩ := call l at' c eq a' r w.body w.sorted
    exact w.blocked v' h
  cases b with
  | var => exact False.elim (out (.head z))
  | app => exact ⟨_, _, _, _, _, _, s, out, w⟩
  | _ => cases z

end FrontierResearch.FailedReturn
