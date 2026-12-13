import FrontierResearch.ChangeDomain

namespace FrontierResearch.ChangeTest
open Tm Regular TypeChange ChangeSubst ChangeDomain
open Delay (P star)

def L := app (lam star star) star
def A := pi L (var 0)
def X := pi star (var 0)
def Γ := [X]
def q : Tm Unit := app (var 0) star
def b : Tm Unit := lam q (var 1)
def B (K : Tm Unit) := pi q K

private theorem e : R P [] star star := .ax trivial
private theorem l : R P [] L star :=
  .app (B := star) (.abs (.wk e e) (.prod (u := ()) e (.wk e e) trivial)) e
private theorem x : R P [] X star := .prod e (.start e) trivial
private theorem k : R P [] A star :=
  .prod l (.reduce rfl (.start l) (show Red L star from .beta)) trivial

private theorem changeDomain : Change A X := .pi (.hit .beta .leaf) .var

private theorem body {Δ : List (Tm Unit)} {K : Tm Unit}
    (h : R P Δ K star) (r : Red K X) :
    R P (K :: Δ) b (B ((K.ren Nat.succ).ren Nat.succ)) := by
  have y : R P (K :: Δ) (var 0) X := .reduce rfl (.start h) (r.ren Nat.succ)
  have t : R P (K :: Δ) star star := .wk ((valid h).sorts trivial) h
  have u : R P (K :: Δ) q star := .app (B := var 0) y t
  exact .abs (.wk (.start h) u) (.prod (u := ()) u (.wk (.wk h h) u) trivial)

private theorem fixed {M} (r : Red X M) : M = X := by
  obtain ⟨_, _, rfl, d, g⟩ := r.pi_inv
  have v := g.preserve (Q := fun t => t = var 0) (by rintro _ _ rfl h; cases h; rfl) rfl
  rw [d.fromSort, v]
  rfl

private theorem target : R P Γ b (B X) := body x .refl

/-- With v:X, the copy in v ★ supplies the annotation and the copy
    below the binder forces an actual change of the assigned type. -/
theorem strict :
    R P (A :: Γ) b (B A) ∧ R P Γ (var 0) X ∧ Change A X ∧
    (¬ R P Γ (var 0) A) ∧ (¬ R P Γ b (B A)) ∧
    (∃ U, Change (B A) U ∧ R P Γ b U) ∧ R P Γ b (B X) := by
  have g : R P (A :: Γ) b (B A) := body (.wk k x) changeDomain.red
  have y : R P Γ (var 0) X := .start x
  have bad : ¬ Red X A := fun r => by cases fixed r
  refine ⟨g, y, changeDomain, fun a => bad (Pair.varInv a .zero), ?_,
    plug changeDomain g y, target⟩
  intro h
  obtain ⟨_, _, r, p, _⟩ := Repair.generation h
  obtain ⟨_, _, eq, _, t⟩ := r.pi_inv
  cases eq
  exact bad ((Pair.varInv p (.succ .zero)).trans t)

/-- The redex is now hidden inside the annotation of a function.
    Its result still depends on the bound variable of X. -/
theorem inside : R P [] (app (lam L X) star) star ∧
    Change (app (lam L X) star) (app (lam star X) star) ∧
    R P [] (app (lam star X) star) star := by
  have h : R P [] (app (lam L X) star) star :=
    .app (B := star) (.reduce rfl (.abs (.wk x l)
      (.prod (u := ()) l (.wk e l) trivial)) (.pi .beta .refl)) e
  have c : Change L star := .hit .beta .leaf
  exact ⟨h, .app (.lam c (.same _)) .sort, preserves (.app (.lam c (.same _)) .sort) h⟩

def H := app (lam star X) star

/-- Same dependent product X, now exposed only by a head step.
    The substitution succeeds even though the two types cannot meet
    along a change from H and an arbitrary reduction from X. -/
theorem hidden :
    R P (H :: Γ) b (B H) ∧ R P Γ (var 0) X ∧ Red H X ∧
    (¬ ∃ Y, Change H Y ∧ Red X Y) ∧ R P Γ (b.inst (var 0)) (B X) := by
  have d : R P [] H star :=
    .app (B := star) (.abs (.wk x e) (.prod (u := ()) e (.wk e e) trivial)) e
  have r : Red H X := .beta (b := X)
  refine ⟨body (.wk d x) r, .start x, r, ?_, target⟩
  rintro ⟨_, c, y⟩
  cases fixed y
  cases c with
  | hit _ t => cases t with | node _ z => cases z

/-- Both mismatches occur in direct applications. -/
private theorem input {K : Tm Unit} (h : R P Γ K star)
    (d : R P (K :: Γ) b (B K)) (r : Red K X)
    (eq : (K.ren Nat.succ).ren Nat.succ = K) :
    R P Γ (app (lam K b) (var 0)) ((B K).inst (var 0)) := by
  have f : R P (K :: Γ) (var 0) X := .reduce rfl (.start h) (r.ren Nat.succ)
  have u : R P (K :: Γ) q star := .app (B := var 0) f (.wk (.wk e x) h)
  have v := Has.wk (Has.wk h h) u
  rw [eq] at v
  have j : R P (K :: Γ) (B K) star := .prod u v trivial
  exact .app (B := B K) (.reduce rfl (.abs d (.prod (u := ()) h j trivial))
    (.pi r .refl)) (.start x)

theorem calls : R P Γ (app (lam A b) (var 0)) (B A) ∧
    R P Γ (app (lam H b) (var 0)) (B H) ∧
    (∃ U, Change (B A) U ∧ R P Γ b U) ∧ R P Γ b (B X) := by
  have d : R P [] H star :=
    .app (B := star) (.abs (.wk x e) (.prod (u := ()) e (.wk e e) trivial)) e
  exact ⟨input (.wk k x) strict.1 changeDomain.red rfl, input (.wk d x) hidden.1 hidden.2.2.1 rfl,
    strict.2.2.2.2.2⟩

theorem limited (S : Type _) : ¬ Probe.Cofinal (paths S) := by
  intro h
  have c : Change (Probe.W : Tm S) Probe.V := (Probe.exactTest _).mp h
  cases c with
  | app f _ => cases f
  | hit _ t => cases t

theorem typedLimit : R P Probe.Control.Γ₄ Probe.Control.call Probe.W ∧
    R P Probe.Control.Γ₄ (var 0) Probe.V ∧
    ¬ ∃ U, Change Probe.W U ∧ R P Probe.Control.Γ₄ (var 0) U :=
  ⟨Probe.Control.input.1, Probe.Control.premises.2.2,
   fun h => limited _ ((Probe.Control.typedTest _).mp h)⟩

end FrontierResearch.ChangeTest
