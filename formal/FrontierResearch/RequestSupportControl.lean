import FrontierResearch.RequestSupportTest

namespace FrontierResearch.RequestSupport.Control
open Tm FinitePlan

/-- A deliberately multivalued specification. -/
def P : Spec Bool := ⟨fun _ _ => True, fun _ _ _ => True⟩
def e : Tm Bool := sort false
def H := pi e (var 0)
def K (B : Tm Bool) := pi B e
def Γ (B : Tm Bool) := [K B, H]
def test (u : Tm Bool) := app (var 0) (lam e (app (var 2) u))
def erase := app (lam e e) (var 0)

theorem multivalued : P.ax false false ∧ P.ax false true ∧
    P.rule false false false ∧ P.rule false false true :=
  ⟨trivial, trivial, trivial, trivial⟩

theorem base : R P [] H e := by
  have a : R P [] e e := .ax trivial
  exact .prod a (.start a) trivial

def child : Node Bool := ⟨e :: Γ H, var 0, false⟩

/-- An external head alone is insufficient. Here the exact child uses the
    newly bound variable even though the whole input has a direct R proof. -/
theorem retained :
    R P (Γ H) (test (var 0)) e ∧
    Plan P (Γ H) (test (var 0)) e [child] ∧
    Request P child ∧ ¬ Below 2 child := by
  have a : R P [] e e := .ax trivial
  have w : R P [H] (K H) e := .wk (.prod base (.wk a base) trivial) base
  have s : R P (Γ H) e e := .wk (.wk a base) w
  have f : R P (e :: Γ H) (var 2) H := .wk (.wk (.start base) w) s
  have d : R P (e :: Γ H) (var 0) e := .start s
  have b : R P (e :: Γ H) (app (var 2) (var 0)) (var 0) := .app f d
  have m : R P (Γ H) (test (var 0)) e := .app (.start w) (.abs (s := false) b (.prod s d trivial))
  have pf : Plan P (e :: Γ H) (var 2) H [] := .get (.succ (.succ .zero))
  have pe : Plan P (Γ H) e e [] := .ax trivial
  have pd : Plan P (e :: Γ H) (var 0) e [] := .get .zero
  have p : Plan P (Γ H) (test (var 0)) e [child] :=
    .app (B := e) (.get (.zero (A := K H) (Ξ := [H]))) (.abs (t := false) pe (.app pf pd) (Subject.sound d) trivial)
  refine ⟨m, p, requested p (Regular.valid (Subject.sound m)) (.head _), ?_⟩
  rintro ⟨j, ⟨v, r, h⟩, _, l⟩
  change Red (var 0) v at r
  change 3 < j + 2 at l
  have eq : v = var 0 := r.preserve (Q := fun t => t = var 0) (by
    intro a b g q; subst a; cases q; rfl) rfl
  subst v
  have u := changed (i := 0) (by omega) h
  cases u

theorem erased :
    R P (Γ (K e)) (test erase) e ∧ Simple 0 (test erase) ∧ ¬ Old 1 erase := by
  have a : R P [] e e := .ax trivial
  have b : R P [] (K e) e := .prod a (.wk a a) trivial
  have w : R P [H] (K (K e)) e := .wk (.prod b (.wk a b) trivial) base
  have s : R P (Γ (K e)) e e := .wk (.wk a base) w
  have f : R P (e :: Γ (K e)) (var 2) H := .wk (.wk (.start base) w) s
  have z : R P (e :: Γ (K e)) e e := .wk s s
  have idc : R P (e :: Γ (K e)) (lam e e) (K e) :=
    .abs (s := false) (.wk z z) (.prod z (.wk z z) trivial)
  have arg : R P (e :: Γ (K e)) erase e := .app idc (.start s)
  have r : Red erase e := .beta
  have res : R P (e :: Γ (K e)) (app (var 2) erase) e :=
    .reduce rfl (.app f arg) r
  have drop : Drops 2 erase := ⟨e, r, fun _ _ _ => rfl⟩
  refine ⟨.app (.start w) (.abs (s := false) res (.prod s z trivial)), ?_, ?_⟩
  · exact ⟨trivial, .inl (.arg (.head (by decide)) drop), trivial, trivial,
      ⟨.inr trivial, trivial, trivial⟩, trivial⟩
  · intro h
    have u := changed (i := 0) (by decide) h
    cases u

end FrontierResearch.RequestSupport.Control
