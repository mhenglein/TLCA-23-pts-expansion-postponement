import JointTransfer

namespace FrontierResearch.JointChecks
open Tm Regular Uniqueness SortPaths
universe u
open DomainLists SortRecovery SortMarker
open OneEntry OneEntry.Label
open OneEntry.Identity (Q Rules Answer)
variable {X Y : OneEntry.Term} {x y : TermM}

/-- Keep exactly X in the assigned product of the first call.
    If it works, X itself has the second sort in the old system. -/
theorem literal (u : R Q [] X (sort a)) :
    R M [] (once (liftOld X)) (pi (liftOld X) bTerm) ↔ R Q [] X (sort b) := by
  refine ⟨?_, fun h => reach (keep u) (keep h) .refl⟩
  intro h
  obtain ⟨_, _, d, e, eq, g⟩ := fromOnce h
  cases eq
  obtain ⟨_, _, l, k, r⟩ := Pair.form g
  cases bOnly k
  obtain ⟨s, _, rfl, t, w⟩ := inside d l
  cases narrow u t w r
  have p := Guard.reduces (fun i : L => i.getD a) e
  change Red _ (Guard.back a (Guard.up X)) at p
  rw [Guard.backUp] at p
  have z := (reflect a l (by intro _ h; cases h) (Guard.cleanRed d (Guard.cleanUp X))).2
  exact Same.below u z p

theorem originalTag (d : R M [] x (sort A0)) : R M [] (once x) (pi x tag) := by
  have w : R M [] (pi x tag) bTerm :=
    .prod d (.wk (show R M [] tag (sort Q0) from .ax Row.useQ) d) (Rules.keep Rule.strict)
  exact wrap (.abs (.wk (.ax Row.self) d) w) w

theorem compareIff (u : R Q [] X (sort a)) (c : Conv (liftOld X) y) :
    Compare M [] (once (liftOld X)) (pi (liftOld X) tag) (pi y bTerm) ↔
    R Q [] X (sort b) := by
  constructor
  · rintro (e | ⟨_, _, _, _, t, e, r⟩)
    · cases sortEq (piParts e).2
    · cases t with
      | next h =>
        cases h
        cases sortEq (piParts e).2
        exact (literal u).mp r
  · intro h
    obtain ⟨_, r, s⟩ := c.join
    exact .inr ⟨_, _, _, Joint.ax (a := none) (p := none) (q := B0) Row.self Row.useB, .next .endAt,
      .trans (.red (.pi r .refl)) (.symm (.red (.pi s .refl))), (literal u).mpr h⟩

theorem inferIff (u : R Q [] X (sort a)) (c : Conv (liftOld X) y) :
    Repair.Infer M [] (once (liftOld X)) (pi y bTerm) ↔ Answer X := by
  constructor
  · rintro ⟨_, r, h⟩
    obtain ⟨_, _, rfl, _, k⟩ := r.pi_inv
    cases k.fromSort
    exact (onceIff u).mp ⟨_, h⟩
  · rintro ⟨_, d, z⟩
    have dx := Guard.reduces some d
    have k := reach (keep u) (keep z) dx
    obtain ⟨_, r, s⟩ := ((Conv.red dx).symm.trans c).join
    exact ⟨_, .pi s .refl, .reduce rfl k (.pi r .refl)⟩

end FrontierResearch.JointChecks
