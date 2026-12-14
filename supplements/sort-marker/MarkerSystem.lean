import PersistentSorting

namespace FrontierResearch.SortMarker
open Tm Regular Uniqueness OneEntry OneEntry.Label
open OneEntry.Identity (Q Rules Answer)
open ExtraArgument.Fixed (q NF)
open Guard (Clean Old changeSort back)

universe u

section Extension

open Guard (cons cleanRen cleanRed cleanInst reduces renames instanceEq)
variable {I : Type u} {H : Spec I} {row : Option I → Prop} {column : I → Prop}
  {Δ : List (Tm (Option I))} {x V : Tm (Option I)}

/-- The only new axioms start at the fresh sort. New product rules, if any,
    require the fresh sort as their second input and return it. -/
def extendBy (H : Spec I) (row : Option I → Prop) (column : I → Prop) : Spec (Option I) where
  ax
    | none, t => row t
    | some i, some j => H.ax i j
    | some _, none => False
  rule
    | some i, some j, some k => H.rule i j k
    | some i, none, none => column i
    | _, _, _ => False

def add (H : Spec I) (row : Option I → Prop) := extendBy H row (fun _ => False)

theorem keep {Γ : List (Tm I)} {m T} {k : Mode} (h : Has H k Γ m T) :
    Has (extendBy H row column) k (Γ.map Guard.up) (Guard.up m) (Guard.up T) :=
  FiniteTable.translate (P := H) some (fun u => u) (fun u => u) h

/-- As in Guard.reflectExtension, induction keeps all the assignments clean.
    Here the row starting at the fresh sort is completely unrestricted. -/
theorem reflect (base : I) (h : R (extendBy H row column) Δ x V) (g : Old Δ) (c : Clean x) :
    Clean V ∧ R H (Δ.map (back base)) (back base x) (back base V) := by
  induction h with
  | @ax s t a =>
    cases s with
    | none => exact False.elim (c rfl)
    | some s =>
      cases t with
      | none => exact False.elim a
      | some t => exact ⟨by simp [Clean], .ax a⟩
  | start _ i =>
    obtain ⟨z, w⟩ := cons.mp g
    refine ⟨(cleanRen _ _).mpr z, ?_⟩
    unfold back
    rw [renames]
    exact .start (i w z).2
  | wk _ _ i j =>
    obtain ⟨z, w⟩ := cons.mp g
    obtain ⟨d, k⟩ := i w ((cleanRen _ _).mp c)
    refine ⟨(cleanRen _ _).mpr d, ?_⟩
    unfold back
    rw [renames, renames]
    exact .wk k (j w z).2
  | @prod _ _ _ s t u _ _ r i j =>
    obtain ⟨l, a⟩ := i g c.1
    obtain ⟨b, k⟩ := j (cons.mpr ⟨c.1, g⟩) c.2
    cases s with
    | none => exact False.elim (l rfl)
    | some s =>
      cases t with
      | none => exact False.elim (b rfl)
      | some t =>
        cases u with
        | none => exact False.elim r
        | some u => exact ⟨by simp [Clean], .prod a k r⟩
  | abs _ _ i j =>
    obtain ⟨b, k⟩ := i (cons.mpr ⟨c.1, g⟩) c.2
    exact ⟨⟨c.1, b⟩, .abs k (j g ⟨c.1, b⟩).2⟩
  | app _ _ i j =>
    obtain ⟨b, k⟩ := i g c.1
    refine ⟨cleanInst b.2 c.2, ?_⟩
    unfold back
    rw [instanceEq]
    exact .app k (j g c.2).2
  | conv bad => cases bad
  | reduce _ _ r i =>
    obtain ⟨z, w⟩ := i g c
    exact ⟨cleanRed r z, .reduce rfl w (reduces _ r)⟩

end Extension

abbrev L := Option Label
abbrev TermM := Tm L
abbrev liftOld := Guard.up (S := Label)
abbrev A0 : L := some a
abbrev B0 : L := some b
abbrev Q0 : L := some (old q)

inductive Row : L → Prop where
  | self : Row none
  | useB : Row B0
  | useQ : Row Q0

def M := add Q Row
def tag : TermM := sort none
def bTerm : TermM := sort B0

theorem selfTag {Γ : List TermM} (v : Valid M .only Γ) : R M Γ tag tag :=
  v.sorts Row.self

theorem otherTag {Γ : List TermM} (v : Valid M .only Γ) : R M Γ tag bTerm :=
  v.sorts Row.useB

theorem bTyped : R M [] bTerm bTerm := .ax Ax.second

theorem inside {X : OneEntry.Term} {U : TermM} {s : L} (l : Red (liftOld X) U)
    (h : R M [] U (sort s)) : ∃ p Y, s = some p ∧ Red X Y ∧ R Q [] Y (sort p) := by
  obtain ⟨c, g⟩ := reflect a h (by intro _ k; cases k) (Guard.cleanRed l (Guard.cleanUp X))
  have d := Guard.reduces (fun t : L => t.getD a) l
  change Red (back a (Guard.up X)) _ at d
  rw [Guard.backUp] at d
  cases s with
  | none => exact (c rfl).elim
  | some p => exact ⟨p, _, rfl, d, g⟩

end FrontierResearch.SortMarker
