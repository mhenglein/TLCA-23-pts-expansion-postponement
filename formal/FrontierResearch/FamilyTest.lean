import FrontierResearch.FamilyRoute
import FrontierResearch.ComponentTest

namespace FrontierResearch.FamilyTest
open Tm Regular BareResult FamilyRoute TypeChange
section
open Delay (P star)

-- In Z : ★ let X be ★ → Z, hidden behind a call in W.
def X : Tm Unit := pi star (var 1)
def W := app (lam star (X.ren Nat.succ)) star
def K : Tm Unit := lam star (var 1)
def out (T : Tm Unit) := pi star ((T.ren Nat.succ).ren Nat.succ)

private theorem ax : R P [] star star := .ax trivial
private theorem xs : R P [star] X star :=
  .prod (.wk ax ax) (.wk (.start ax) (.wk ax ax)) trivial

private theorem ws : R P [star] W star := by
  have d : R P [star] star star := .wk ax ax
  have f : R P [star] (lam star (X.ren Nat.succ)) (pi star star) :=
    .abs (.wk xs d) (.prod (u := ()) d (.wk d d) trivial)
  exact .app (B := star) f d

private theorem wx : Red W X := .beta (b := X.ren Nat.succ)

private theorem wrap {Γ : List (Tm Unit)} {T : Tm Unit} (h : R P Γ T star) :
    R P (T :: Γ) K (out T) := by
  have d : R P (T :: Γ) star star := (valid h).extend h |>.sorts trivial
  exact .abs (.wk (.start h) d) (.prod (u := ()) d (.wk (.wk h h) d) trivial)

private theorem xn : Arrows X := by
  have leaf : Arrows (var 0 : Tm Unit) := by
    apply Arrows.leaf .var
    intro A B r
    cases (Bare.var.fixed r)
  exact Arrows.next .sort leaf

/-- Neither the old tree change nor the nonproduct lemma applies.
    Retyping the same body forces a different result assignment. -/
theorem hidden :
    R P [star] W star ∧ R P [star] X star ∧ Red W X ∧ Stable P 0 [star] W ∧
    (¬ ∃ Y, Change W Y ∧ Red X Y) ∧ R P [W,star] K (out W) ∧
    (∃ U, Red (out W) U ∧ R P [X,star] K U) ∧ ¬ R P [X,star] K (out W) := by
  have p : Stable P 0 [star] W := (arrows xn).change (.symm (.red wx))
  refine ⟨ws, xs, wx, p, ?_, wrap ws, FamilySubst.move p (.red wx) (wrap ws) xs, ?_⟩
  · rintro ⟨_, t, r⟩
    cases xn.bareTerm.fixed r
    cases t with
    | hit _ h => cases h with | node _ b => cases b
  · intro h
    obtain ⟨_, _, r, b, _⟩ := Repair.generation h
    obtain ⟨_, _, e, _, y⟩ := r.pi_inv
    cases e
    have k := (Pair.varInv b (.succ .zero)).trans y
    obtain ⟨_, _, e, _⟩ := Red.pi_inv (A := star) (B := var 3) k
    cases e

theorem exactSubstitution :
    R P [X,star] (var 0) (X.ren Nat.succ) ∧
    (¬ R P [X,star] (var 0) (W.ren Nat.succ)) ∧
    ∃ U, Red ((out (W.ren Nat.succ)).inst (var 0)) U ∧ R P [X,star] (K.inst (var 0)) U := by
  have y : R P [X,star] (var 0) (X.ren Nat.succ) := .start xs
  have c := Conv.red (wx.ren Nat.succ)
  have p : Stable P 0 [X,star] (W.ren Nat.succ) := by
    apply Stable.change _ c.symm
    have leaf : Arrows (var 1 : Tm Unit) := by
      apply Arrows.leaf .var
      intro A B r
      cases (Bare.var.fixed r)
    exact arrows (Arrows.next .sort leaf)
  refine ⟨y, ?_, FamilySubst.substitute p c (wrap (.wk ws xs)) y⟩
  intro h
  obtain ⟨_, _, e, _⟩ := Red.pi_inv (A := star) (B := var 2) (Pair.varInv h .zero)
  cases e

/-- Even a neutral application can end the list of arrows. -/
theorem openResult : Stable P 0 [pi star star] (pi star (app (var 1) star)) ∧
    R P [pi star star] (pi star (app (var 1) star)) star := by
  have l : R P [] (pi star star) star := .prod ax (.wk ax ax) trivial
  have d : R P [pi star star] star star := .wk ax l
  have y : R P [pi star star] (app (var 0) star) star :=
    .app (B := star) (.start l) d
  have b : Bare (app (var 0) star) := .app .var .sort
  have a : Arrows (app (var 0) star) :=
    .leaf b (by intro _ _ r; cases b.fixed r)
  exact ⟨arrows (.next .sort a), .prod d (.wk y d) trivial⟩

def H := pi star (var 0)
def G := pi (pi star star) star
def u := app (var 0) (lam star (var 0))

/-- A lambda-free dependent product need not satisfy the condition.
    The first type argument is a normal application containing a lambda. -/
theorem specialization :
    R P [] H star ∧ Bare H ∧ R P [G] u star ∧ ListAt P [G] H u ∧ Miss P [] H := by
  have l : R P [] (pi star star) star := .prod ax (.wk ax ax) trivial
  have g : R P [] G star := .prod l (.wk ax l) trivial
  have j : R P [] (lam star (var 0)) (pi star star) := .abs (.start ax) l
  have d : R P [G] u star := .app (B := star) (.start g) (.wk j g)
  have w : ListAt P [G] H u :=
    .arg (A := star) (E := var 0) (.red .refl) (Subject.sound d) (.nil (.red .refl))
  have e : MapTo P .ordinary [] [G] var := ⟨valid (Subject.sound d), fun l => by cases l⟩
  refine ⟨.prod ax (.start ax) trivial, .prod .sort .var, d, w, _, _, _,
    e, fun i p => ⟨_, p, rfl⟩, w, ?_⟩
  intro V r b
  obtain ⟨_, _, f, q, eq | ⟨_, _, z, _⟩⟩ := Root.fromApp r
  · subst V
    obtain ⟨_, _, rfl, _⟩ := Root.fromLam q
    cases b with | app _ b => cases b
  · cases Bare.var.fixed f
    cases z
end

section
open ComponentTest (poly polyBlocked o newProduct)
def universal := pi o (var 0)

/-- In λ2 the same product is stable at all depths. A fresh variable
    can occur in the new endpoint, so fixed shifts alone do not suffice. -/
theorem fresh :
    (∀ n, Stable poly n [] universal) ∧
    D poly [o] (var 0) o ∧ ListAt poly [o] universal (var 0) ∧
    (¬ ∃ Y : Tm Bool, Y.ren Nat.succ = var 0) := by
  have h : D poly [o] (var 0) o := .start (.ax ⟨rfl,rfl⟩)
  refine ⟨fun _ => inert ⟨_, .red .refl, Subject.sound newProduct.1⟩
    (fun t _ => polyBlocked.2 t), h, .arg (A := o) (E := var 0) (.red .refl) h
    (.nil (.red .refl)), ?_⟩
  rintro ⟨Y, e⟩
  cases Y <;> cases e

theorem arbitrary (n : Nat) :
    ∃ args : List (Tm Bool), args.length = n ∧
      Spines.Spine poly (fun _ _ _ => True) [] universal args universal := by
  induction n with
  | zero => exact ⟨[], rfl, .nil (.red .refl)⟩
  | succ n i =>
    obtain ⟨args, rfl, w⟩ := i
    have d := Subject.sound newProduct.1
    exact ⟨universal :: args, rfl, .cons (.red .refl) d d trivial w⟩
end

end FrontierResearch.FamilyTest
