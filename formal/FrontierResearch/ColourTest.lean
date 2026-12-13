import FrontierResearch.SortColour
import FrontierResearch.OddWalk
import FrontierResearch.Ranks
import FrontierResearch.Pair

namespace FrontierResearch.ColourTest
open Tm Regular SortColour
abbrev S := Bool × Bool
def s : S := (false, false)
def t : S := (true, false)
def s' : S := (false, true)
def t' : S := (true, true)

def P : Spec S where
  ax x y := x.1 = y.1
  rule x y z := x.1 ≠ z.1 ∧ y.1 = z.1

theorem rules : Rules P Prod.fst := ⟨fun l k => Eq.trans (Eq.symm l) k, fun h => h⟩
theorem ep : EP P := postponement rules

theorem multiple :
    P.ax s s ∧ P.ax s s' ∧ s ≠ s' ∧ P.rule s t t ∧ P.rule s t t' ∧ t ≠ t' :=
  ⟨rfl, rfl, by decide, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, by decide⟩

theorem noRank (r : S → Nat) : ¬ Ranks.Ordered P r := by
  intro g
  have l : r s < r t := (g multiple.2.2.2.1).1
  have u : r t < r s := (g (show P.rule t s s from ⟨by decide, rfl⟩)).1
  exact Nat.lt_asymm l u

def a := sort s
def b := sort t
def G := pi a b
def H := pi b a
def L := lam a b
def twice := lam G (lam G (app (var 2) (app (var 1) (app (var 2) (app (var 0) a)))))
def term := app (app twice L) L
def result := app (var 0) b

private theorem da : R P [] a a := .ax rfl
private theorem db : R P [] b b := .ax rfl
private theorem st : P.rule s t t := ⟨by decide, rfl⟩
private theorem ts : P.rule t s s := ⟨by decide, rfl⟩
private theorem dG : R P [] G b := .prod da (.wk db da) st
private theorem dH : R P [] H a := .prod db (.wk da db) ts

/-- The same actual function type has two distinct sorts of one colour. -/
theorem twoSorts : R P [] G b ∧ R P [] G (sort t') :=
  ⟨dG, .prod da (.wk db da) multiple.2.2.2.2.1⟩

/-- In k : b → a, pass the same lambda to both parameters of
    λg:G.λf:G.k (g (k (f a))). Both functions get called. -/
theorem twiceTyped : R P [H] twice (pi G (pi G a)) := by
  have dg : R P [H] G b := .wk dG dH
  have dg' : R P [G, H] G b := .wk dg dg
  have df : R P [G, G, H] (var 0) G := .start dg'
  have d : R P [G, G, H] (var 1) G := .wk (.start dg) dg'
  have k : R P [G, G, H] (var 2) H := .wk (.wk (.start dH) dg) dg'
  have e : R P [G, G, H] a a := .wk (.wk (.wk da dH) dg) dg'
  have w : R P [G, H] (pi G a) a := .prod dg' e ts
  have p : R P [G, G, H] (app (var 0) a) b := .app (B := b) df e
  have q : R P [G, G, H] (app (var 2) (app (var 0) a)) a := .app (B := a) k p
  exact .abs (.abs (.app (B := a) k (.app (B := b) d q)) w) (.prod dg w ts)

theorem exampleCall : R P [H] term a ∧ Red term result ∧ R P [H] result a := by
  have l : R P [H] L G := .wk (.abs (.wk db da) dG) dH
  have i : R P [H] (app twice L) (pi G a) := .app (B := pi G a) twiceTyped l
  refine ⟨.app (B := a) i l, ?_, .app (B := a) (.start dH) (.wk db dH)⟩
  exact .trans (.app (.beta (A := G) (b := lam G
    (app (var 2) (app (var 1) (app (var 2) (app (var 0) a)))))) .refl)
    (.trans .beta (.app .refl (.trans (.app .refl (.app .refl .beta)) .beta)))

/-- An alternating assignment is impossible at a diagonal rule,
    even if the rest of the specification has no axioms. -/
theorem diagonal {X : Type _} {Q : Spec X} {p q : X} (h : Q.rule p q p)
    (c : X → Bool) : ¬ Rules Q c := fun z => (z.rule h).1 rfl

/-- This cyclic example also needs a final expansion at k b. -/
def larger := app (lam b a) b

theorem last :
    D P [H] result larger ∧ Final P [H] result larger ∧ ¬ R P [H] result larger := by
  have w : R P [] H a := dH
  have l : R P [] (lam b a) H := .abs (.wk da db) w
  have g : R P [] larger a := .app (B := a) l db
  have q : Red larger a := .beta (b := a)
  have d : D P [H] result larger :=
    .conv rfl (Subject.sound exampleCall.2.2) (Subject.sound (.wk g w)) (.symm (.red q))
  refine ⟨d, ep _ _ _ d, ?_⟩
  intro bad
  obtain ⟨_, _, f, _, p⟩ := Pair.appInv bad
  have k : Red H _ := Pair.varInv f .zero
  obtain ⟨_, _, eq, _, r⟩ := k.pi_inv
  cases eq
  cases r.fromSort
  have u : Red a larger := p
  cases u.fromSort

/-- The graph can be coloured even though the sort rule cannot. -/
theorem notNecessary :
    EP Erasure.Control.flat ∧ ¬ ∃ c, Rules Erasure.Control.flat c := by
  refine ⟨Functions.Control.flatEP, ?_⟩
  rintro ⟨c, r⟩
  have k := r.rule (show Erasure.Control.flat.rule false false true from ⟨rfl, rfl, rfl⟩)
  exact k.1 k.2

end FrontierResearch.ColourTest
