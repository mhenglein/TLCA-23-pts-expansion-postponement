import FrontierResearch.Erasing

namespace FrontierResearch.UniversalTest
open Tm Guard FiniteTable Universal Erasing
universe u
variable {S : Type u} {P : Spec S}

/-- The single finite-table test needs no equality decision on
    arbitrary sorts. The code of each table already has equality. -/
theorem finiteCriterion : EP Ω ↔ FiniteTest :=
  ⟨fun h => finite (Universal.necessary h), fun h => Universal.sufficient (transfer h)⟩

theorem ordinaryCriterion : EP Ω ↔ Ordinary :=
  ⟨Erasing.necessary, fun h => Erasing.criterion.mpr (restrict (one h))⟩

theorem stepCriterion : EP Ω ↔ Test :=
  ⟨fun h => one (Erasing.necessary h), fun h => Erasing.criterion.mpr (restrict h)⟩

theorem withEquality [DecidableEq S] (h : LastDomain) : EP P :=
  Universal.sufficient (transfer (finite (preserve h)))

/-- Classical equality is used only to number the finitely many
    relevant names when the original sort type is arbitrary. -/
theorem sufficient (h : LastDomain) : EP P := by
  letI := Classical.typeDecidableEq S
  exact withEquality h

def lifted : Spec (ULift.{u} Code) where
  ax s t := Ω.ax s.down t.down
  rule s t v := Ω.rule s.down t.down v.down

/-- Ω has a fixed small type of sorts. Lift it to the universe
    quantified over by the converse, and erase the lift again. -/
theorem pull (h : EP lifted.{u}) : Ordinary := by
  intro K d
  let f := @ULift.up.{u,0} Code
  let g := @ULift.down.{u,0} Code
  have a := translate (Q := lifted.{u}) f (fun r => r) (fun r => r) d
  have b := Repair.exactSort (Repair.drop (h _ _ _ a))
  have c := translate (Q := Ω) g (fun r => r) (fun r => r) b
  rw [roundTrip (g := g) (f := f) (erase K) (fun _ _ => rfl)] at c
  exact c

theorem criterion : (∀ (X : Type u) (Q : Spec X), EP Q) ↔ LastDomain :=
  ⟨fun h => restrict (one (pull (h _ lifted.{u}))), fun h _ _ => sufficient h⟩

theorem erasing : (∀ (X : Type u) (Q : Spec X), EP Q) ↔ Ordinary :=
  criterion.trans (Erasing.criterion.symm.trans ordinaryCriterion)

theorem oneStep : (∀ (X : Type u) (Q : Spec X), EP Q) ↔ Test :=
  criterion.trans (Erasing.criterion.symm.trans stepCriterion)

theorem finiteTables :
    (∀ (X : Type u) (Q : Spec X), EP Q) ↔
      ∀ n (a : Table (Fin (n+1))), EP a.spec := by
  rw [criterion, ← Erasing.criterion, finiteCriterion]
  exact ⟨fun h n a => Universal.sufficient (h n a),
    fun h n a => Universal.necessary (h n a)⟩

/-- Any failure leaves one step retaining ordinary typing. Both
    surrounding applications themselves contract directly to e. -/
theorem failure (bad : ¬ EP P) :
    ∃ Γ T U, One T U ∧ R Ω [] (sample Γ T) e ∧ D Ω [] (sample Γ U) e ∧
      (¬ R Ω [] (sample Γ U) e) ∧ One (sample Γ T) e ∧ One (sample Γ U) e := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply sufficient
  intro Γ T U d r
  apply Classical.byContradiction
  intro miss
  have u : D Ω [] (sample Γ U) e :=
    Subject.reduction (Subject.sound d) (.app .refl (move Γ r).red)
  exact no ⟨Γ,T,U,r,d,u,miss,erases _,erases _⟩

namespace Controls

def t : Table Nat := ⟨[(0,0),(0,1)], [(0,0,2)]⟩
def atom (i : Nat) : Term := sort (tag t i)
def redex := app (lam (atom 0) (atom 0)) (atom 0)

theorem alternatives :
    R Ω [] (atom 0) (atom 0) ∧ R Ω [] (atom 0) (atom 1) ∧ atom 0 ≠ atom 1 ∧
    R Ω [] (pi (atom 0) (atom 0)) (atom 2) ∧ ¬ ∃ s, Ω.ax (tag t 2) s := by
  have a : R Ω [] (atom 0) (atom 0) := .ax ⟨rfl, by simp [t, Table.spec]⟩
  refine ⟨a, .ax ⟨rfl, by simp [t, Table.spec]⟩, by simp [atom, tag],
    .prod a (.wk a a) ⟨rfl,rfl,by simp [t, Table.spec]⟩, ?_⟩
  rintro ⟨_|⟨r,i⟩,p⟩
  · cases p
  · simp [Ω, tag, t, Table.spec] at p

/-- The test has a genuine internal contraction, under a binder
    and inside the domain of the final product. -/
theorem exampleStep :
    One redex (atom 0) ∧ redex ≠ atom 0 ∧
    R Ω [] (sample [atom 0] redex) e ∧ R Ω [] (sample [atom 0] (atom 0)) e := by
  have a := alternatives.1
  have b := Has.wk a a
  have d : R Ω [] redex (atom 0) :=
    .app (B := atom 0) (.abs b alternatives.2.2.2.1) a
  have step : One redex (atom 0) := .beta (b := atom 0)
  have k : R Ω [atom 0] redex (atom 0) := .wk d a
  exact ⟨step, (by intro eq; cases eq), pack k, pack b⟩

theorem noLeak {s : Code} (d : R Ω [] (atom 0) (sort s)) : select t s ≠ none :=
  (retrieve (t := t) (Δ := []) (x := sort 0) d).1

def blank : Table Nat := ⟨[],[]⟩

theorem outside :
    ¬ R Ω [] (atom 0) e ∧ ¬ R Ω [] (atom 0) (sort (tag blank 0)) :=
  ⟨fun h => noLeak (s := none) h rfl,
   fun h => noLeak (s := tag blank 0) h (by simp [select,tag,t,blank])⟩

theorem wrongDomain :
    R Ω [] (atom 0) (atom 0) ∧ One (erase (atom 0)) e ∧
      ¬ ∃ A, R Ω [] (erase (atom 0)) A :=
  ⟨alternatives.1, erases _, fun ⟨_,h⟩ => outside.1 (argument h)⟩

/-- The head redex still contracts when its argument is untypable. -/
theorem reject :
    One (erase (atom 2)) e ∧ ¬ ∃ A, D Ω [] (erase (atom 2)) A := by
  refine ⟨erases _, ?_⟩
  rintro ⟨_,d⟩
  cases Uniqueness.view d with
  | app _ a _ =>
    cases Uniqueness.view a with
    | ax p _ => exact alternatives.2.2.2.2 ⟨_,p⟩

end Controls
end FrontierResearch.UniversalTest
