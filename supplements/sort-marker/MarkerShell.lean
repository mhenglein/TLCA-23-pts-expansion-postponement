import MarkerCriterion

namespace FrontierResearch.SortMarker
open Tm Regular Uniqueness OneEntry OneEntry.Label
open OneEntry.Identity (Q Rules Answer)
open ExtraArgument.Fixed (q NF)
open Guard (Clean Old changeSort back)

abbrev L1 := Option L
abbrev TermN := Tm L1
abbrev m1 : L1 := some none
abbrev b1 : L1 := some B0

inductive NewRow : L1 → Prop where
  | self : NewRow none
  | atM : NewRow m1
  | atB : NewRow b1

/-- Add g:g, g:m and g:b. The single new rule is (m,g,g). -/
def N := extendBy M NewRow (fun i => i = none)
def g : TermN := sort none
def shell (A : TermN) := app (lam A g) g
def annotation (X : OneEntry.Term) := Guard.up (probe X)

variable {X : OneEntry.Term} {A V : TermN}

theorem shellStep (A : TermN) : WeakHead.Step (shell A) g := .root

theorem shellNormal (r : Red (shell A) V) : Red V g :=
  NF.sort.down ((Conv.red r).symm.trans (.red (shellStep A).red))

theorem normalAnnotation (X : OneEntry.Term) :
    Red (annotation X) (sort m1) :=
  Guard.reduces some (returns _ _)

theorem argM : R N [] g (sort m1) := .ax NewRow.atM
theorem argB : R N [] g (sort b1) := .ax NewRow.atB
theorem argSelf : R N [] g g := .ax NewRow.self
theorem high : R N [] (sort b1) (sort b1) := keep bTyped

theorem run {p : L1} (d : Red A (sort m1)) (f : R N [] (lam A g) (pi A (sort p))) :
    R N [] (shell A) (sort p) :=
  .app (B := sort p) (.reduce rfl f (.pi d .refl)) argM

theorem early (r : Red A (sort m1)) (u : R N [] A (sort m1)) : R N [] (shell A) g :=
  run r (.abs (.wk argSelf u)
    (.prod u (.wk argSelf u) (show N.rule m1 none none from rfl)))

theorem late (r : Red A (sort m1)) (u : R N [] A (sort b1)) :
    R N [] (shell A) (sort b1) :=
  run r (.abs (.wk argB u)
    (.prod u (.wk high u) (show N.rule b1 b1 b1 from Rules.keep Rule.inner)))

theorem request (r : Red A (sort m1)) (u : D N [] A (sort b1)) :
    D N [] (shell A) (sort b1) :=
  .app (B := sort b1) (.abs (.wk (Subject.sound argB) u)
    (.prod u (.wk (Subject.sound high) u) (show N.rule b1 b1 b1 from Rules.keep Rule.inner)))
    (.conv rfl (Subject.sound argM) u (.symm (.red r)))

theorem readShell (h : R N [] (shell A) (sort b1)) :
    ∃ i j, R N [] A (sort i) ∧ N.rule i b1 j := by
  obtain ⟨_, _, f, _, z⟩ := Pair.appInv h
  obtain ⟨_, _, e, t, v⟩ := Repair.generation f
  obtain ⟨p, rfl⟩ := assigned t (p := none) rfl
  obtain ⟨_, _, eq, _, r⟩ := e.pi_inv
  cases eq
  cases r.fromSort
  change Red (sort p) (sort b1) at z
  cases z.fromSort
  obtain ⟨_, i, x, y, k⟩ := Pair.form v
  cases view (Subject.sound y) with
  | ax a' c =>
    cases sortEq c
    cases i with
    | none => exact False.elim a'
    | some i =>
      cases i with
      | none => exact False.elim a'
      | some p =>
        change Ax b p at a'
        cases a'
        exact ⟨_, _, x, k⟩

end FrontierResearch.SortMarker
