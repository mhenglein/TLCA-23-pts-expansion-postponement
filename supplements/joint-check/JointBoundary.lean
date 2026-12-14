import JointCompare

namespace FrontierResearch.JointChecks
open Tm Regular Uniqueness SortPaths
universe u
open DomainLists SortRecovery SortMarker
open OneEntry OneEntry.Label
open OneEntry.Identity (Q Rules Answer)
variable {X Y : OneEntry.Term} {x y : TermM}

theorem originalProduct (d : R M [] x (sort A0)) : R M [] (pi x tag) bTerm :=
  .prod d (.wk (show R M [] tag (sort Q0) from .ax Row.useQ) d) (Rules.keep Rule.strict)

theorem ordinaryInner (d : R M [] x (sort A0)) (v : R M [] y bTerm) (c : Conv x y) :
    D M [] (inner x) (pi y bTerm) := by
  obtain ⟨_, l, r⟩ := c.join
  exact .conv rfl (Subject.sound (innerB d)) (Subject.sound (piB v))
    ((Conv.red (.pi l .refl)).trans (.symm (.red (.pi r .refl))))

theorem atLambda (d : R M [] x (sort A0)) (v : R M [] y bTerm) (c : Conv x y)
    (no : ¬ Compare M [] (once x) (pi x tag) (pi y bTerm)) :
    Critical M [] bTerm ((inner x).ren Nat.succ) := by
  have u := originalProduct d
  have g : R M [] (inner x) (pi x tag) := .abs (.wk (.ax Row.self) d) u
  have t : D M [] bTerm bTerm := Subject.sound bTyped
  have f : M.rule B0 B0 B0 := Rules.keep Rule.inner
  have h := ordinaryInner d v c
  refine critical (.wk g bTyped) (.prod bTyped (.wk u bTyped) f)
    (.wk h t) (.prod t (.wk (Subject.sound (piB v)) t) f) ?_ ?_ ?_
  · intro i j r s
    cases bOnly r
    cases view s with
    | ax p e =>
      cases sortEq e
      exact (valid r).sorts p
  · obtain ⟨_, s, w⟩ := c.join
    have k : Conv (pi x bTerm) (pi y bTerm) :=
      (Conv.red (.pi s .refl)).trans (.symm (.red (.pi w .refl)))
    exact .inr ⟨_, _, _, Joint.ax (a := none) (p := none) (q := B0) Row.self Row.useB,
      .next .endAt, Spines.convRen k Nat.succ, .wk (innerB d) bTyped⟩
  · intro m
    have i := m.apply bTyped
    rw [inst_ren_succ, inst_ren_succ] at i
    exact no i

/-- For an actual R-typed one-argument call the literal comparison
    fails, and a reduct of the requested type works. -/
def Tight (x y : TermM) :=
  R M [] (once x) (pi x tag) ∧ D M [] (once x) (pi y bTerm) ∧
  (¬ Compare M [] (once x) (pi x tag) (pi y bTerm)) ∧
  Repair.Infer M [] (once x) (pi y bTerm) ∧
  Critical M [] bTerm ((inner x).ren Nat.succ)

theorem tight (d : R Q [] X (sort a)) (v : R Q [] Y (sort b)) (c : Conv X Y)
    (no : ¬ D Q [] X (sort b)) (w : Answer X) : Tight (liftOld X) (liftOld Y) := by
  have h := Guard.converts some c
  have n := fun z => no (Subject.sound ((compareIff d h).mp z))
  exact ⟨originalTag (keep d), ordinary (keep d) (keep v) h, n, (inferIff d h).mpr w,
    atLambda (keep d) (keep v) h n⟩

open OneEntry.Control (U V W)

theorem actual : Tight (liftOld (OneEntry.wrap U)) (liftOld (OneEntry.wrap V)) := by
  obtain ⟨d,v,c,_,_,_,n⟩ := Same.incomparable
  exact tight d v c n ⟨OneEntry.wrap W,.pi .refl Control.square.left.red, Same.changed.2.2⟩

theorem incompatible : ¬ CompatibleLists M := by
  obtain ⟨_, _, _, _, z⟩ := actual
  exact (Site.here z).incompatible

end FrontierResearch.JointChecks
