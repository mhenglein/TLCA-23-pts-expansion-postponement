import FrontierResearch.LocalBodiesDomains
import FrontierResearch.RequestSupportControl

namespace FrontierResearch.LocalBodies.Control
open Tm Regular FinitePlan RequestSupport
open RequestSupport.Control
open ExtraArgument.Fixed (NF)

/-- The call f d returns d. The argument fails the old-prefix check but
    the result trace needs only the variable rule of Check. -/
theorem dependent :
    R P (Γ H) (test (var 0)) e ∧ ¬ Pass 0 (test (var 0)) ∧
    Check (Γ H) 0 false (test (var 0)) := by
  refine ⟨retained.1, ?_, .app .var (.lam .sort ?_)⟩
  · intro h
    rcases h.2.2.2 with bad | c
    · cases bad
    cases c with
    | arg _ d =>
      obtain ⟨_, r, o⟩ := d
      cases NF.var.frozen r
      cases changed (i := 0) (by decide) o
  · have w : Trace (e :: Γ H) (var 2) H := .head (.succ (.succ .zero))
    refine .trace (.app .var .var) (.arg (a := var 0) w (Red.refl (t := pi e (var 0)))) id
      (fun _ _ => .refl) ?_
    intro V r
    change Red (var 0) V at r
    cases NF.var.frozen r
    exact .var

theorem erasing : Pass 0 (test erase) ∧ R P (Γ (K e)) (test erase) e := by
  have a : Drops 2 erase := ⟨e, .beta, fun _ _ _ => rfl⟩
  exact ⟨⟨trivial, trivial, ⟨trivial, ⟨trivial, trivial, .inl trivial⟩, trivial⟩,
    .inr (.arg (.head (by decide)) a)⟩, erased.1⟩

/-- Reach across a second binder, with the empty old prefix. -/
theorem outer :
    Check (S := Bool) [] 0 false (lam e (lam e (var 1))) ∧
    R P [] (lam e (lam e (var 1))) (pi e (K e)) := by
  have a : R P [] e e := .ax trivial
  have b : R P [e] e e := .wk a a
  have h : R P [e] (K e) e := .prod b (.wk b b) trivial
  refine ⟨normalDomains (oldZero _) ?_ ?_,
    .abs (s := false) (.abs (.wk (.start a) b) h) (.prod a h trivial)⟩
  · exact ⟨trivial, ⟨trivial, trivial, .inl trivial⟩, .inl trivial⟩
  · exact ⟨.sort, trivial, .sort, trivial, trivial⟩

/-- A reducible domain and an identity whose assigned domain has changed. -/
def source := app (lam e e) e

theorem reduct {X} (r : Red source X) : X = source ∨ X = e := by
  obtain ⟨_, _, h, a, rfl | ⟨_, _, eq, z⟩⟩ := Root.fromApp r
  · cases (show NF (lam e e) from .lam .sort .sort).frozen h
    cases a.fromSort
    exact .inl rfl
  · cases (show NF (lam e e) from .lam .sort .sort).frozen h
    cases eq
    exact .inr (Red.fromSort (s := false) z)

theorem changedDomain :
    ¬ Domains (lam source (var 0)) ∧ Check [e] 1 true (lam source (var 0)) ∧
    R P [e] (lam source (var 0)) (K e) ∧ R P [e] (K e) (sort true) := by
  have a : R P [] e e := .ax trivial
  have b : R P [e] e e := .wk a a
  have r : Red source e := .beta
  have y : R P [e] (lam e e) (K e) :=
    .abs (s := false) (.wk b b) (.prod b (.wk b b) trivial)
  have x : R P [e] source e := .app y b
  have u : R P [e] (lam source (var 0)) (pi source source) :=
    .abs (s := false) (.start x) (.prod x (.wk x x) trivial)
  have c : Check [e] 1 true (lam source (var 0)) := by
    apply Check.nested
    · intro X z
      rcases reduct z with rfl | rfl
      · exact .app (.lam .sort .sort) .sort
      · exact .sort
    · intro X z
      have t : Red X e := by
        rcases reduct z with rfl | rfl
        · exact r
        · exact .refl
      refine .trace .var (.head .zero) (fun _ => e) ?_ (fun _ _ => .sort)
      intro V g
      obtain ⟨_, l, w⟩ := Conv.join ((Conv.red g).symm.trans (.red (t.ren Nat.succ)))
      rwa [Red.fromSort (s := false) w] at l
  have h := (sound (lo := 0) (n := 0) (P := P) (fun _ h => by omega)
    ⟨rfl, by decide⟩ c).2 rfl
  have q : R P [e] (lam source (var 0)) (K e) := .reduce rfl u (.pi r r)
  have d : D P [e] (K e) (sort true) := .prod (Subject.sound b) (Subject.sound (.wk b b)) trivial
  obtain ⟨_, s, w⟩ := h rfl a (q := true) (t := false) trivial q d
  have nf : NF (K e) := .pi .sort .sort
  cases nf.frozen s
  exact ⟨(fun g => by cases g.1.frozen r), c, q, w⟩

end FrontierResearch.LocalBodies.Control
