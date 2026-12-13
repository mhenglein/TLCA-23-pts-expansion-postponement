import FrontierResearch.ExtraArgument.Fixed.Bounds

namespace FrontierResearch.ExtraArgument.Fixed
open Tm Regular Uniqueness
open PairWitness (nodes)
open HeadCall (CanType)

universe u
section
variable {I : Type u} {P : Spec I} {Γ : List (Tm I)} {A : Tm I}

/-- A first declaration from the oldest end that has no assignable
    normal reduct in its original prefix. Newer entries are irrelevant. -/
def Obstruction (P : Spec I) (Γ : List (Tm I)) :=
  ∃ Δ A Ξ s, Γ = Ξ ++ A :: Δ ∧ Prepared P Δ ∧ R P Δ A (sort s) ∧
    ∀ X, Red A X → NF X → ¬ CanType P Δ X ∧ ¬ Check X ∧ 9 ≤ nodes X

theorem first (v : Valid P .only Γ) (h : ¬ Prepared P Γ) : Obstruction P Γ := by
  induction Γ with
  | nil => exact (h ⟨v,by intro _ _ l; cases l⟩).elim
  | cons A Γ ih =>
    obtain ⟨s, a⟩ := ProductHead.previous (v.vars .zero)
    by_cases t : Prepared P Γ
    · refine ⟨Γ,A,[],s,rfl,t,a,?_⟩
      intro X l n
      have d := Subject.reduction (Subject.sound a) l
      have bad : ¬ CanType P Γ X := by
        rintro ⟨_,y⟩
        obtain ⟨_,z⟩ := ProductHead.someSort y d
        exact h (t.push a l n z)
      have no : ¬ Check X := fun c => bad ⟨_,Repair.exactSort (restore n c t d)⟩
      exact ⟨bad,no,Nat.le_of_not_lt (fun k => no (smallSorted d k))⟩
    · obtain ⟨Δ,Z,Ξ,p,eq,y⟩ := ih (valid a) t
      exact ⟨Δ,Z,A::Ξ,p,congrArg (List.cons A) eq,y⟩

theorem normalLast (h : Prepared P Γ) {r : I} {X : Tm I}
    (d : D P Γ (Early.lastArg r) X) : CanType P Γ (Early.lastArg r) := by
  obtain ⟨_,_,k⟩ := restore (.lam .sort .var)
    (show Check (Early.lastArg r) by simp [Early.lastArg, Check, Spine]) h d
  exact ⟨_,k⟩

end

variable {Γ : List T} {U V A B : T} {p : S}

theorem sevenNF : NF seven :=
  .pi .sort (.app .var (.lam .sort .var) (by intro _ _ h; cases h))

theorem sevenCheck : Check seven := by
  change Check (pi E (app (var 2) (lam Rr (var 2))))
  simp [Check, Spine, E, Rr]

theorem failure (u : R Θ Γ U (sort p)) (d : Ordinary Γ U) (bad : ¬ Answer Γ U) :
    (∃ f a, U = app f a) ∧ R Θ Γ U E ∧
    (∀ A B, Red U (pi A B) → D Θ Γ (pi A B) (sort q) ∧
      ¬ CanType Θ Γ (pi A B) ∧ 7 ≤ nodes (pi A B)) ∧
    Obstruction Θ (U :: Γ) := by
  refine ⟨?_, baseSort u d, ?_, ?_⟩
  · obtain ⟨_,_,l⟩ := reaches d
    cases l with
    | nil => exact (bad (direct u d)).elim
    | cons step _ => cases step <;> exact ⟨_,_,rfl⟩
  · intro A B l
    exact ⟨ordinaryProduct u d l, fun x => bad ((criterion u d).mpr ⟨_,_,l,x⟩),
      Nat.le_of_not_lt (fun k => bad (belowSeven u d l k))⟩
  · obtain ⟨_, g⟩ := d
    exact first ((valid u).extend u) (fun h => bad (normalLast h g))

/-- The seven-node normal form itself passes the syntactic check.
    Any obstruction in this reduction must occur strictly earlier. -/
theorem earlier (t : R Θ Γ (start V) E) (bad : ¬ Answer Γ (start V)) :
    Obstruction Θ Γ := by
  apply first (valid t)
  exact fun h => bad (normalCase t (ordinaryStart t) h (step V).red sevenNF sevenCheck)

theorem inherited (bad : ¬ ∀ (I : Type u) (P : Spec I), EP P) :
    ∃ Γ Z, R Θ Γ (start Z) E ∧ Ordinary Γ (start Z) ∧ ¬ Answer Γ (start Z) ∧
      Obstruction Θ Γ := by
  refine Classical.byContradiction fun h => ?_
  apply bad
  apply sevenCriterion.mpr
  intro Γ Z t
  refine Classical.byContradiction fun no => ?_
  exact h ⟨Γ,Z,t,ordinaryStart t,no,earlier t no⟩

end FrontierResearch.ExtraArgument.Fixed
