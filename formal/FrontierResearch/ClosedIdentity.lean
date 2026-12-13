import FrontierResearch.SingletonControl
import FrontierResearch.FreshSpine

/-! A closed call. The function uses its argument once and the supplied
    argument is the identity. All varying syntax is in annotations. -/
namespace FrontierResearch.OneEntry.Identity
open Tm Label Regular
open PairWitness (up)
open HeadCall (CanType Recover)
open Erasing (One)

inductive Rules : Label → Label → Label → Prop where
  | keep {s t p} : Rule s t p → Rules s t p
  | self : Rules a a a

def Q : Spec Label := ⟨Ax,Rules⟩
def arrow (X Y : Term) := pi X (up Y)
def ident (X : Term) := lam X (var 0)
def result (X Y : Term) := pi X (pi (sort b) (up (up Y)))
def fnBody (X : Term) := lam (up X) (lam (sort b) (app (var 2) (var 1)))
def call (X Y : Term) := app (lam (arrow X Y) (fnBody X)) (ident X)
def after (X : Term) :=
  lam X (lam (sort b) (app (ident (up (up X))) (var 1)))

def Answer (X : Term) := ∃ Z, Red X Z ∧ R Q [] Z (sort b)
def Test := ∀ {X Y T}, R Q [] (call X Y) T → Recover Q [] (after X)

variable {Γ : List Term} {A B X Y Z V W : Term} {s t : Label}

theorem extend (h : R P Γ X Y) : R Q Γ X Y := by
  induction h with
  | ax i => exact .ax i
  | start _ i => exact .start i
  | wk _ _ i j => exact .wk i j
  | prod _ _ k i j => exact .prod i j (Rules.keep k)
  | abs _ _ i j => exact .abs i j
  | app _ _ i j => exact .app i j
  | conv k => cases k
  | reduce _ _ k i => exact .reduce rfl i k

theorem rootEq (X : Term) : (fnBody X).inst (ident X) = after X := by
  change lam ((up X).inst (ident X)) _ = _
  rw [up,inst_ren_succ]
  rfl

theorem step (X Y : Term) : One (call X Y) (after X) := by
  rw [← rootEq]
  exact .beta

theorem second (X : Term) : One (after X) (lam X N) :=
  .body (.body .beta)

theorem above (X Y : Term) : up (arrow X Y) = arrow (up X) (up Y) := by
  simp only [arrow, up, ren, ren_ren]
  rfl

theorem applyArrow {f x} (d : R Q Γ f (arrow X Y)) (v : R Q Γ x X) :
    R Q Γ (app f x) Y := by
  have k := Has.app d v
  rw [up,inst_ren_succ] at k
  exact k

theorem identity (x : R Q Γ X (sort a)) : R Q Γ (ident X) (arrow X X) :=
  .abs (.start x) (.prod x (.wk x x) Rules.self)

theorem function (x : R Q [] X (sort a)) (y : R Q [] Y (sort b)) :
    R Q [] (lam (arrow X Y) (fnBody X)) (arrow (arrow X Y) (result X Y)) := by
  have d : R Q [] (arrow X Y) (sort a) := .prod x (.wk y x) (Rules.keep Rule.outer)
  have i := Has.wk x d
  have j := Has.wk y d
  have c : R Q [up X,arrow X Y] (sort b) (sort b) := (valid (Has.start i)).sorts Ax.second
  have f := Has.wk (Has.start d) i
  change R Q _ (var 1) (up (up (arrow X Y))) at f
  rw [above,above] at f
  have m := applyArrow f (Has.start i)
  have g := Has.prod (P := Q) c (.wk (.wk j i) c) (Rules.keep Rule.inner)
  have u := Has.prod (P := Q) i g (Rules.keep Rule.outer)
  have w : up (result X Y) = result (up X) (up Y) := by
    simp only [up,result,ren,ren_ren]
    rfl
  change R Q _ _ (pi _ (up (result X Y)))
  rw [w]
  exact .abs (.abs (.abs (.wk m c) g) u) (.prod d u Rules.self)

/-- Domain matching takes place on the two assigned types only.
    No R typing at the common reduct is assumed. -/
theorem start (x : R Q [] X (sort a)) (y : R Q [] Y (sort b)) (c : Conv X Y) :
    R Q [] (call X Y) (result X Y) := by
  obtain ⟨Z,l,r⟩ := c.join
  have i : R Q [] (ident X) (arrow X Z) :=
    .reduce rfl (identity x) (.pi .refl (l.ren Nat.succ))
  have v : R Q [] (lam (arrow X Y) (fnBody X)) (arrow (arrow X Z) (result X Y)) :=
    .reduce rfl (function x y) (.pi (.pi .refl (r.ren Nat.succ)) .refl)
  exact applyArrow v i

end FrontierResearch.OneEntry.Identity
