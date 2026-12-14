import Examples

/-! The new recovery theorem does not follow from exact erased-type reflection:
    the same three-sort specification supplies a counterexample to Reflects.
    This adapts C016's no-image argument to the axiom-stable table. -/
namespace FrontierResearch.SortRecovery.ReflectionBoundary
open Tm Regular Uniqueness Collapse
open Examples (Label table T I E)
open Examples.Label
open ExtraArgument.Fixed (NF)

def subject : Tm Label := lam (sort t) (var 1)
def target : Tm Label := pi (sort t) T
def erasedTarget : Tm Unit := pi (sort ()) (erase E)

/-- The original typing uses the variable's reduced assignment T. -/
theorem setup : R table [E] subject target := by
  have empty := Examples.typings (valid (Has.ax Examples.Ax.zz :
    R table [] (sort z) (sort z)))
  have e := empty.2.2.2.1
  have a : R table [E] (sort t) (sort t) := .wk (.ax Examples.Ax.tt) e
  have localTypes := Examples.typings ((valid e).extend e)
  have v : R table [sort t, E] (var 1) E := .wk (.start e) a
  exact .abs (.reduce rfl v Examples.reduces)
    (.prod a (.wk localTypes.2.1 a) Examples.Rule.outer)

/-- The erased system can keep the unreduced application as the codomain. -/
theorem image : R Delay.P ([E].map erase) (erase subject) erasedTarget := by
  have e := (Examples.typings (valid (Has.ax Examples.Ax.zz :
    R table [] (sort z) (sort z)))).2.2.2.1
  have h : R Delay.P [] (sort ()) (sort ()) := .ax trivial
  have d : R Delay.P [] (erase E) (sort ()) := Collapse.typing e
  have a : R Delay.P [erase E] (sort ()) (sort ()) := .wk h d
  have b : R Delay.P [sort (), erase E] (erase E) (sort ()) := .wk (.wk d d) a
  have v : R Delay.P [sort (), erase E] (var 1) (erase E) := .wk (.start d) a
  exact .abs v (.prod (u := ()) a b trivial)

private theorem normalI : NF I := .lam .sort .var
private theorem normalT : NF T := .pi .sort .sort

/-- There are exactly two possible reduct shapes of this identity call. -/
theorem eRed {V : Tm Label} (h : Red E V) : V = E ∨ V = T := by
  obtain ⟨_, _, hf, ha, k⟩ := Root.fromApp h
  rw [normalI.frozen hf, normalT.frozen ha] at k
  rcases k with c | ⟨_, _, c, r⟩
  · exact .inl c
  · cases c
    exact .inr (normalT.frozen r)

private theorem noProduct {Γ : List (Tm Label)} {s : Label}
    (h : R table Γ (pi (sort t) E) (sort s)) : False := by
  cases view (Subject.sound h) with
  | prod domain codomain rule _ =>
    cases view domain with
    | ax a c =>
      cases a
      cases sortEq c
      cases rule
      exact Examples.noOrdinaryOne codomain

/-- No original R assignment has the requested image, even without asking
    that it convert to the original assignment. -/
theorem noImage {V : Tm Label} (g : R table [E] subject V)
    (eq : erase V = erasedTarget) : False := by
  obtain ⟨C, _, r, hb, hp⟩ := Repair.generation (A := sort t) (b := var 1) g
  have lookup : Lookup [sort t, E] 1 E := .succ .zero
  have path := Pair.varInv hb lookup
  rcases eRed path with rfl | rfl
  · exact noProduct hp
  · obtain ⟨_, _, rfl, _, rb⟩ := r.pi_inv
    rw [normalT.frozen rb] at eq
    have impossible : erase T = erase E :=
      (Tm.pi.inj (show pi (erase _) (erase T) = pi (sort ()) (erase E) from eq)).2
    cases impossible

theorem notReflects : ¬ Reflects table := by
  intro reflect
  obtain ⟨_, g, _, eq⟩ := reflect (U := erasedTarget) (Subject.sound setup) image
  exact noImage g eq

theorem separation : AxStable table ∧ ¬ Reflects table :=
  ⟨Examples.stable, notReflects⟩

end FrontierResearch.SortRecovery.ReflectionBoundary
