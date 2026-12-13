/- The union-of-chains form of the maximality principle.
   Only sets of decisions will be needed below. -/
namespace FrontierResearch.Maximal
universe u
variable {α : Type u}

abbrev SetOf (α : Type u) := α → Prop
def Sub (A B : SetOf α) := ∀ ⦃x⦄, A x → B x
def Chain (C : SetOf (SetOf α)) :=
  ∀ ⦃A B⦄, C A → C B → Sub A B ∨ Sub B A
def join (C : SetOf (SetOf α)) : SetOf α := fun x => ∃ A, C A ∧ A x

variable {A B D : SetOf α}

theorem Sub.trans (i : Sub A B) (j : Sub B D) : Sub A D := fun _ x => j (i x)
theorem Sub.antisymm (i : Sub A B) (j : Sub B A) : A = B :=
  funext fun _ => propext ⟨fun h => i h, fun h => j h⟩

/-- Iterate one chosen extension, closing under arbitrary unions.
    Comparability will follow, even when f is not monotone. -/
private inductive Tower (f : SetOf α → SetOf α) : SetOf α → Prop where
  | step {A : SetOf α} : Tower f A → Tower f (f A)
  | sum (C : SetOf (SetOf α)) : (∀ B, C B → Tower f B) → Tower f (join C)

variable {f : SetOf α → SetOf α}

private def Prior (f : SetOf α → SetOf α) (A : SetOf α) :=
  ∀ ⦃B⦄, Tower f B → Sub B A → ¬ Sub A B → Sub (f B) A

private theorem cut (inc : ∀ A, Sub A (f A)) (p : Prior f A) (b : Tower f B) :
    Sub B A ∨ Sub (f A) B := by
  induction b with
  | @step B h ih =>
    rcases ih with l | r
    · by_cases k : Sub A B
      · cases l.antisymm k
        exact .inr (fun _ x => x)
      · exact .inl (p h l k)
    · exact .inr (r.trans (inc B))
  | sum C _ ih =>
    by_cases k : ∃ Y, C Y ∧ Sub (f A) Y
    · obtain ⟨Y, m, r⟩ := k
      exact .inr (fun _ x => ⟨Y, m, r x⟩)
    · left
      rintro _ ⟨Y, m, y⟩
      exact ((ih Y m).resolve_right (fun r => k ⟨Y, m, r⟩)) y

private theorem prior (inc : ∀ A, Sub A (f A)) (a : Tower f A) : Prior f A := by
  induction a with
  | @step A _ ih =>
    intro B h _ n
    have i := (cut inc ih h).resolve_right n
    by_cases k : Sub A B
    · cases i.antisymm k
      exact fun _ x => x
    · exact (ih h i k).trans (inc A)
  | sum C _ ih =>
    intro B h _ n
    apply Classical.byContradiction
    intro bad
    apply n
    rintro x ⟨Y, m, y⟩
    have p := ih Y m
    by_cases i : Sub Y B
    · exact i y
    · have j := (cut inc p h).resolve_right (fun k => i ((inc Y).trans k))
      exact (bad (fun _ z => ⟨Y, m, p h j i z⟩)).elim

private theorem linear (inc : ∀ A, Sub A (f A)) : Chain (Tower f) := by
  intro A B a b
  exact (cut inc (prior inc a) b).elim Or.inr (fun i => .inl ((inc A).trans i))

/-- A predicate closed under chain unions (including the empty chain)
    has a maximal member. -/
theorem existsMax {V : SetOf (SetOf α)}
    (up : ∀ C, Chain C → (∀ A, C A → V A) → V (join C)) :
    ∃ A, V A ∧ ∀ B, V B → Sub A B → Sub B A := by
  have extend (A : SetOf α) :
      ∃ B, Sub A B ∧ (V A → V B) ∧ (Sub B A → ∀ D, V D → Sub A D → Sub D A) := by
    by_cases g : ∃ D, V D ∧ Sub A D ∧ ¬ Sub D A
    · obtain ⟨D, v, i, n⟩ := g
      exact ⟨D, i, fun _ => v, fun h => (n h).elim⟩
    · refine ⟨A, fun _ x => x, fun h => h, ?_⟩
      intro _ D v i
      exact Classical.byContradiction (fun n => g ⟨D, v, i, n⟩)
  let f A := Classical.choose (extend A)
  have spec (A) := Classical.choose_spec (extend A)
  have inc (A) : Sub A (f A) := (spec A).1
  have ok : ∀ A, Tower f A → V A := by
    intro A a
    induction a with
    | @step A _ ih => exact (spec A).2.1 ih
    | sum C h ih =>
      exact up C (fun X Y i j => linear inc (h X i) (h Y j)) ih
  let T := join (Tower f)
  have t : Tower f T := .sum _ (fun _ i => i)
  exact ⟨T, ok T t, (spec T).2.2 (fun _ x => ⟨f T, .step t, x⟩)⟩

end FrontierResearch.Maximal
