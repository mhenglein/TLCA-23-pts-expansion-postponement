import FrontierResearch.ActualIdentityRecover

namespace FrontierResearch.ActualIdentity
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules)
open NormalReturn (arr)
open ClosedReturn (Lost)
open Erasing (One)
universe u
variable {S : Type u} {P : Spec S} {e p : S} {T m Y A C : Tm S} {i : Nat} {q : Tm S}
  {b a V X : Tm S} {n : Nat} {F G : Tm S → Prop}

theorem Route.red (j : Route F n m b) : Red m b := by
  induction j with
  | done => exact .refl
  | step _ h _ i => exact h.one.red.trans i

theorem Route.boundary (j : Route F n m b) (yes : G m) (no : ¬ G b) :
    ∃ X V k, Red m X ∧ F X ∧ Cut X V ∧ Route F k V b ∧ G X ∧ ¬ G V := by
  induction j with
  | done => exact (no yes).elim
  | @step n m a b x u d i =>
    by_cases t : G a
    · obtain ⟨_, _, _, h, w⟩ := i t no
      exact ⟨_, _, _, u.one.red.trans h, w⟩
    exact ⟨_, _, _, .refl, x, u, d, yes, t⟩

theorem Cut.parallel (h : Cut m T) : Par m T := by
  induction h with
  | root => exact .beta (.id _) .var
  | left _ _ j => exact .app j (.id _)
  | right _ _ j => exact .pi (.id _) j

theorem loseProduct (v : R P [] V (sort e)) (l : Lost P [V] C) :
    Lost P [] (pi V C) := by
  intro B k p y
  obtain ⟨_, _, rfl, h, j⟩ := k.pi_inv
  obtain ⟨_, w⟩ := codomain y
  exact l j _ (SingleChange.returnUp v h w)

theorem loseLater (v : R P [] V (sort e)) (l : Lost P [V] C) (p : Red V X) :
    Lost P [X] C := by
  intro _ j _ t
  exact l j _ (SingleChange.returnUp v p t)

theorem reapply (r : Rules P e) (a : R P [] A (sort e)) (c : R P [A] C (sort e))
    (h : Red A T) (u : R P [] q T) : R P [] (app (lam A C) q) (sort e) := by
  have l := Has.abs c (Has.prod a ((valid c).sorts r.ax) (r.rule _))
  exact .app (B := sort e) (.reduce rfl l (.pi h .refl)) u

/-- One deterministic cut on the declaration alone suffices. Both
    the product and the direct identity call lose all sorts after
    their first complete development. -/
structure Crossing (P : Spec S) (e : S) (Y C X V : Tm S) : Prop where
  normal : NF Y
  domain : R P [] Y (sort e)
  first : R P [] X (sort e)
  step : Cut X V
  rest : ∃ n, Route (fun a => R P [] a (sort e)) n V (arr Y Y)
  body : R P [X] C (sort e)
  product : R P [] (pi X C) (sort e)
  under : Lost P [V] C
  productLoss : Lost P [] (pi V C)
  developed : Lost P [] (dev (pi X C))
  typed : R P [] (app (lam X C) (ident Y)) (sort e)
  plugged : Lost P [] (C.inst (ident Y))
  callLoss : Lost P [] (dev (app (lam X C) (ident Y)))

theorem Crossing.notEP (j : Crossing P e Y C X V) : ¬ EP P :=
  rootFailure j.typed j.plugged

end FrontierResearch.ActualIdentity
