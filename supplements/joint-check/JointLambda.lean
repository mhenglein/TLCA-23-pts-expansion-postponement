import JointBoundary

namespace FrontierResearch.JointChecks
open Tm Regular Uniqueness SortPaths
universe u
open DomainLists SortRecovery SortMarker
open OneEntry OneEntry.Label
open OneEntry.Identity (Q Rules Answer)
variable {X Y : OneEntry.Term} {x y : TermM}

def tower (x v : TermM) := pi bTerm ((pi x v).ren Nat.succ)

/-- Form the assignment at the literal annotation, then reduce
    that assignment if a well-sorted intermediate domain is needed. -/
theorem first (d : R M [] x (sort A0)) : R M [] (outer x) (tower x tag) := by
  have w := originalProduct d
  have f : R M [] (inner x) (pi x tag) := .abs (.wk (.ax Row.self) d) w
  exact .abs (.wk f bTyped) (.prod bTyped (.wk w bTyped) (show M.rule B0 B0 B0 from
    Rules.keep Rule.inner))

theorem second (d : R M [] x (sort A0)) (v : R M [] y bTerm) (c : Conv x y) :
    D M [] (outer x) (tower y bTerm) := by
  have t := Subject.sound bTyped
  exact .abs (.wk (ordinaryInner d v c) t)
    (.prod t (.wk (Subject.sound (piB v)) t) (show M.rule B0 B0 B0 from Rules.keep Rule.inner))

theorem through (d : R M [] x (sort A0)) (v : R M [] y bTerm) (k : Red x y) :
    R M [] (outer x) (tower y bTerm) := by
  have f := Has.reduce rfl (innerB d) (Red.pi k Red.refl)
  exact .abs (.wk f bTyped)
    (.prod bTyped (.wk (piB v) bTyped) (show M.rule B0 B0 B0 from Rules.keep Rule.inner))

theorem peel {v : TermM} (d : R M [] (outer x) (tower y v)) : R M [] (once x) (pi y v) := by
  have k := Has.app d bTyped
  rw [inst_ren_succ] at k
  exact k

theorem below (k : Red x y) (v : TermM) : Red (tower x v) (tower y v) :=
  .pi .refl ((Red.pi k (.refl (t := v))).ren Nat.succ)

theorem cut (h : Repair.Infer M [] (outer x) (tower y bTerm)) :
    Repair.Infer M [] (once x) (pi y bTerm) := by
  obtain ⟨_, r, z⟩ := h
  obtain ⟨_, _, rfl, j, k⟩ := r.pi_inv
  cases j.fromSort
  have l := k.sub (single bTerm)
  rw [← inst, inst_ren_succ] at l
  exact ⟨_, l, .app z bTyped⟩

theorem unchanged (d : R Q [] X (sort a)) :
    R M [] (outer (liftOld X)) (tower (liftOld X) bTerm) ↔ R Q [] X (sort b) :=
  ⟨fun h => (literal d).mp (peel h), fun h => through (keep d) (keep h) .refl⟩

theorem relaxed (d : R Q [] X (sort a)) (c : Conv (liftOld X) y) :
    Repair.Infer M [] (outer (liftOld X)) (tower y bTerm) ↔ Answer X := by
  refine ⟨fun h => (inferIff d c).mp (cut h), ?_⟩
  rintro ⟨_, r, z⟩
  have s := Guard.reduces some r
  obtain ⟨_, j, k⟩ := ((Conv.red s).symm.trans c).join
  exact ⟨_, below k _, .reduce rfl (through (keep d) (keep z) s) (below j _)⟩

end FrontierResearch.JointChecks
