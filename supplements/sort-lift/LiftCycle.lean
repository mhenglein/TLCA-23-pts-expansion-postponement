import LiftCompare

namespace FrontierResearch.SortLift
open Tm Regular Uniqueness SortPaths LambdaInput
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {m n T U A B E X Y a : Tm S} {p q s t i j k l : S} {σ τ : Nat → Tm S}

variable {v w z : S × S} {F G : S × S → Prop}

/-- All vertices after the first satisfy F. An edge may change an input. -/
inductive Walk (P : Spec S) (F : S × S → Prop) : S × S → S × S → Prop where
  | nil {v : S × S} : Walk P F v v
  | cons {v w z : S × S} : F w → Edge P False v w → Walk P F w z → Walk P F v z

theorem Walk.trans {u : S × S} (h : Walk P F v w) (k : Walk P F w u) : Walk P F v u := by
  induction h with
  | nil => exact k
  | cons f e _ ih => exact .cons f e (ih k)

theorem Walk.mono (h : Walk P F v w) (f : ∀ y, F y → G y) : Walk P G v w := by
  induction h with
  | nil => exact .nil
  | cons y e _ ih => exact .cons (f _ y) e ih

theorem Walk.endAt (h : Walk P F v w) (f : F v) : F w := by
  induction h with
  | nil => exact f
  | cons y _ _ ih => exact ih y

theorem Exit.finish (h : Exit P v) :
    ∃ a b, Walk P (Loss P) v a ∧ Edge P True a b ∧ Loss P b := by
  induction h with
  | last y e => exact ⟨_, _, .nil, e, y⟩
  | step y e _ ih =>
    obtain ⟨_, _, k, d, f⟩ := ih
    exact ⟨_, _, .cons y e k, d, f⟩

/-- Choose a reachable vertex that cannot reach any element of the
    given finite list without also being reachable back from it. -/
theorem sink (x : F v) (L : List (S × S)) :
    ∃ w, Walk P F v w ∧ F w ∧ ∀ z ∈ L, Walk P F w z → Walk P F z w := by
  induction L with
  | nil => exact ⟨_, .nil, x, fun _ k => by cases k⟩
  | cons a xs ih =>
    obtain ⟨w, d, y, f⟩ := ih
    by_cases h : Walk P F w a ∧ ¬ Walk P F a w
    · refine ⟨a, d.trans h.1, h.1.endAt y, ?_⟩
      intro z mem e
      rcases List.mem_cons.mp mem with rfl | k
      · exact .nil
      · exact (h.2 (e.trans (f z k (h.1.trans e)))).elim
    · refine ⟨w, d, y, ?_⟩
      intro z mem e
      rcases List.mem_cons.mp mem with rfl | k
      · exact Classical.byContradiction (fun no => h ⟨e, no⟩)
      · exact f _ k e

theorem palettePairs (f : Palette S) : Palette (S × S) := by
  obtain ⟨L, mem⟩ := f
  exact ⟨L.flatMap (fun i => L.map (fun j => (i,j))), fun (i,j) =>
    List.mem_flatMap.mpr ⟨i, mem _, List.mem_map.mpr ⟨j, mem _, rfl⟩⟩⟩

/-- A nonempty cycle of actual losses, with a specified changed edge.
    The approach to that edge can also be taken through actual losses. -/
theorem cycleFrom (f : Palette S) (h : Loss P v) :
    ∃ a b, Walk P (Loss P) v a ∧ Edge P True a b ∧ Loss P b ∧ Walk P (Loss P) b a := by
  obtain ⟨L, mem⟩ := palettePairs f
  obtain ⟨w, path, y, k⟩ := sink (P := P) h L
  obtain ⟨a, b, d, e, z⟩ := (escape (finiteInputs f) y).finish
  have t := k b (mem _) (d.trans (.cons z e.weak .nil))
  exact ⟨a, b, path.trans d, e, z, t.trans d⟩

/-- A condition on the specification alone, with no quantified term. -/
def Cycle (P : Spec S) :=
  ∃ a b, Edge P True a b ∧ Walk P (fun _ => True) b a

theorem cycle (f : Palette S) (h : Loss P v) : Cycle P := by
  obtain ⟨_, _, _, e, _, d⟩ := cycleFrom f h
  exact ⟨_, _, e, d.mono (fun _ _ => trivial)⟩

end FrontierResearch.SortLift
