import FrontierResearch.Diagonal
import FrontierResearch.Certify

namespace FrontierResearch.DiagonalTest
open Tm Regular Saturation SpineDepth Diagonal
universe u

/-- Full direct forwarding through variables. The context, the type
    and its possible reducts are otherwise completely unrestricted. -/
theorem direct {S : Type u} {P : Spec S} {Γ : List (Tm S)} {T U V : Tm S}
    {i j k r : Nat} (l : Lookup Γ i T) (p : Red T V) (normal : ∀ {X}, Red V X → X = V) :
    ¬ D P Γ (app (app (app (app (var i) (var j)) (var k)) (var r)) (var i)) U := by
  intro h
  have c := Chain.variables (args := [var j, var k, var r]) l l h
  exact impossible c ⟨inertHead .var, inertHead .var, inertHead .var, trivial⟩ p normal

/-- The type in the previous test need not even normalize if it has
    a reduct with a variable-headed last domain. -/
theorem early {S : Type u} {P : Spec S} {Γ : List (Tm S)}
    {T U A B C L E : Tm S} {i j k r b : Nat} (l : Lookup Γ i T)
    (p : Red T (pi A (pi B (pi C (pi L E))))) (v : AtHead b L) :
    ¬ D P Γ (app (app (app (app (var i) (var j)) (var k)) (var r)) (var i)) U := by
  intro h
  have c := Chain.variables (args := [var j, var k, var r]) l l h
  obtain ⟨_, q, z⟩ := unbounded c
    ⟨inertHead .var, inertHead .var, inertHead .var, trivial⟩ p 2
  obtain ⟨_, _, rfl, _, q⟩ := q.pi_inv
  obtain ⟨_, _, rfl, _, q⟩ := q.pi_inv
  obtain ⟨_, _, rfl, _, q⟩ := q.pi_inv
  obtain ⟨_, _, rfl, d, _⟩ := q.pi_inv
  have r := v.red d
  cases z with
  | cod z =>
    cases z with
    | cod z =>
      cases z with
      | cod z =>
        cases z with
        | dom z =>
          cases z with
          | cod => cases r

open Delay (star P)
abbrev Term := Tm Unit

-- For A:★, B:★→★, u:A→ΠX:★.B X, use λh:A.(u h) A.
def fam : Term := pi star star
def tailType : Term :=
  pi fam (pi (pi (var 1) (pi star (app (var 2) (var 0))))
    (pi (pi (pi (var 2) (app (var 2) (var 3))) star)
      (app (var 0) (lam (var 3) (app (app (var 2) (var 0)) (var 4))))))
def K : Term := pi star tailType
def G : Term := lam star tailType
def I : Term := lam K (var 0)
def sample : Term := app (app (app (var 0) K) G) I
def answer : Term :=
  pi (pi (pi K (app G K)) star) (app (var 0) (lam K (app (app I (var 0)) K)))

private theorem singleton {X : Term} (x : R P [] X star) : Valid P .only [X] :=
  (valid x).extend x

/-- A sorter for this result can keep both G K and I h uncontracted. -/
theorem partialCall : R P [] K star ∧ R P [K] sample answer ∧ R P [K] answer star := by
  have k : R P [] K star := Certify.certificate (k := 20) rfl
  exact ⟨k, Certify.sound (k := 24) (singleton k) rfl, Certify.sound (k := 24) (singleton k) rfl⟩

-- Live products and lambdas give genuine self-calls at finite types.
def X : Term := pi star (pi (var 0) star)
def Y : Term := pi fam (pi (app (var 0) star) star)
def Z : Term := pi X star

theorem productArg : R P [X] (app (app (var 0) X) (var 0)) star ∧
    Exit empty (copies (word [X]) 2) X := by
  have v := singleton (X := X) (Certify.certificate (k := 8) rfl)
  exact ⟨Certify.sound (k := 12) v rfl, .cod (.dom (.hit (i := 0) (.inr ⟨_, _, .refl⟩) .var))⟩

theorem lambdaArg : R P [Y] (app (app (var 0) (lam star Y)) (var 0)) star ∧
    Exit empty (copies (word [lam star Y]) 2) Y := by
  have v := singleton (X := Y) (Certify.certificate (k := 10) rfl)
  exact ⟨Certify.sound (k := 15) v rfl,
    .cod (.dom (.hit (i := 0) (.inl ⟨_, _, .refl⟩) (.app .var)))⟩

theorem twoCalls : Chain P [Z, X] X (word [Z] ++ word (S := Unit) []) X := by
  have v := singleton (X := X) (Certify.certificate (k := 8) rfl)
  have z : R P [X] Z star := Certify.sound (k := 10) v rfl
  have a : R P [Z, X] (app (app (var 1) Z) (var 0)) star :=
    Certify.sound (k := 15) (v.extend z) rfl
  have b : R P [Z, X] (app (var 0) (var 1)) star :=
    Certify.sound (k := 10) (v.extend z) rfl
  have x₁ : Lookup [Z, X] 1 X := .succ .zero
  have z₀ : Lookup [Z, X] 0 Z := .zero
  exact .trans (.variables (args := [Z]) x₁ z₀ (Subject.sound a))
    (.variables (args := []) z₀ x₁ (Subject.sound b))

end FrontierResearch.DiagonalTest
