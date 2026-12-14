import MarkerSystem

namespace FrontierResearch.SortMarker
open Tm Regular Uniqueness OneEntry OneEntry.Label
open OneEntry.Identity (Q Rules Answer)
open ExtraArgument.Fixed (q NF)
open Guard (Clean Old changeSort back)

variable {X Y Z : OneEntry.Term} {x y f t : TermM}

def inner (x : TermM) := lam x tag
def outer (x : TermM) := lam bTerm ((inner x).ren Nat.succ)
def once (x : TermM) := app (outer x) bTerm
def twice (x t : TermM) := app (once x) t

def witness (x : TermM) := app (PersistentSorting.bottom A0) x
def probe (X : OneEntry.Term) := twice (liftOld X) (witness (liftOld X))

theorem first (x : TermM) : WeakHead.Step (once x) (inner x) := by
  have g := WeakHead.Step.root (A := bTerm) (b := (inner x).ren Nat.succ) (a := bTerm)
  rwa [inst_ren_succ] at g

theorem stops (x t : TermM) : WeakHead.Step (twice x t) (app (inner x) t) ∧
    WeakHead.Step (app (inner x) t) tag := ⟨.left (first x), .root⟩

theorem returns (x t : TermM) : Red (twice x t) tag :=
  (stops x t).1.red.trans (stops x t).2.red

theorem converges (r : Red (twice x t) y) : Red y tag :=
  NF.sort.down ((Conv.red r).symm.trans (.red (returns x t)))

theorem supply (u : R M [] x (sort A0)) : R M [] (witness x) x :=
  .app (B := var 0) (PersistentSorting.bottomTyped Ax.first Rules.self) u

/-- The outer binder can only accept an inner product of sort b. -/
theorem wrap {k : Mode} (h : Has M k [] (inner x) (pi y t))
    (d : Has M k [] (pi y t) bTerm) : Has M k [] (once x) (pi y t) := by
  have z : Has M k [] bTerm bTerm := .ax Ax.second
  have g := Has.abs (.wk h z) (.prod z (.wk d z) (show M.rule B0 B0 B0 from Rules.keep Rule.inner))
  have r := Has.app g z
  rw [inst_ren_succ] at r
  exact r

theorem cheap (u : R M [] x (sort A0)) (w : R M [] t x) : R M [] (twice x t) tag := by
  have d : R M [] (pi x tag) bTerm :=
    .prod u (.wk (show R M [] tag (sort Q0) from .ax Row.useQ) u) (Rules.keep Rule.strict)
  have h : R M [] (inner x) (pi x tag) := .abs (.wk (.ax Row.self) u) d
  exact .app (B := tag) (wrap h d) w

theorem innerB (u : R M [] x (sort A0)) : R M [] (inner x) (pi x bTerm) :=
  .abs (.wk (.ax Row.useB) u)
    (.prod u (.wk bTyped u) (show M.rule A0 B0 A0 from Rules.keep Rule.outer))

theorem piB (v : R M [] y bTerm) : R M [] (pi y bTerm) bTerm :=
  .prod v (.wk bTyped v) (Rules.keep Rule.inner)

theorem reach (u : R M [] x (sort A0)) (v : R M [] y bTerm) (d : Red x y) :
    R M [] (once x) (pi y bTerm) :=
  wrap (.reduce rfl (innerB u) (.pi d .refl)) (piB v)

theorem ordinary (u : R M [] x (sort A0)) (v : R M [] y bTerm) (c : Conv x y) :
    D M [] (once x) (pi y bTerm) := by
  obtain ⟨_, d, e⟩ := c.join
  have k := Subject.sound (piB v)
  exact wrap (.conv rfl (Subject.sound (innerB u)) k
    (.trans (.red (.pi d .refl)) (.symm (.red (.pi e .refl))))) k

theorem initial (x : R Q [] X (sort a)) : R M [] (probe X) tag :=
  cheap (keep x) (supply (keep x))

theorem requested (x : R Q [] X (sort a)) (y : R Q [] Y (sort b)) (c : Conv X Y) :
    D M [] (probe X) bTerm :=
  .app (B := bTerm) (ordinary (keep x) (keep y) (Guard.converts some c))
    (.conv rfl (Subject.sound (supply (keep x))) (Subject.sound (keep y)) (Guard.converts some c))

theorem restore (x : R Q [] X (sort a)) (z : Answer X) : R M [] (probe X) bTerm := by
  obtain ⟨_, d, v⟩ := z
  have k := Guard.reduces some d
  exact .app (B := bTerm) (reach (keep x) (keep v) k) (.reduce rfl (supply (keep x)) k)

end FrontierResearch.SortMarker
