import FrontierResearch.InertModel.Fixed
import FrontierResearch.InertModel.Fundamental
import FrontierResearch.SignedRules

namespace FrontierResearch.InertModel
open Tm RuleRoute FamilyRoute FiniteTable SortPaths
universe u
variable {S : Type u} {P : Spec S} {A : Table S} {Γ : List (Tm S)} {m T : Tm S}
  {s t : S} {b : Bool}

/-- There is a walk of odd domain parity returning to s, and from s
    a (possibly empty) walk to some active sort t. -/
def Obstruction (P : Spec S) :=
  ∃ s t, Path P s s true ∧ Reach P s t ∧ Active P t

private theorem liftPath (e : In A P) (h : Path A.spec s t b) : Path P s t b := by
  induction h with
  | nil => exact .nil
  | dom _ r i => exact .dom i (e.2 r)
  | cod _ r i => exact .cod i (e.2 r)

/-- An active sort reached from an odd return must itself be a product
    result for the argument of Q043 to be obstructed. -/
def OutputObstruction (P : Spec S) :=
  ∃ s t, Path P s s true ∧ Reach P s t ∧ Active P t ∧ Output P t

theorem finiteSafe (h : ∀ ⦃p⦄, Path A.spec p p true → Safe A.spec p) : EP A.spec := by
  obtain ⟨_,k⟩ := fixedSafe h
  exact sufficient k

theorem outputOnSupport (e : In A P) (h : D A.spec Γ m T) (bad : ¬ Final P Γ m T) :
    OutputObstruction A.spec := by
  apply Classical.byContradiction
  intro n
  have k : ∀ ⦃p⦄, Path A.spec p p true → Safe A.spec p :=
    fun p a q r u o => n ⟨p,q,a,r,u,o⟩
  apply bad
  rcases finiteSafe k Γ m T h with g | ⟨X,q,z,w,r⟩
  · exact .inl (SignedRules.enlarge e g)
  · exact .inr ⟨X,q,SignedRules.enlarge e z,SignedRules.enlarge e w,r⟩

theorem outputRequired (h : ¬ EP P) : OutputObstruction P := by
  apply Classical.byContradiction
  intro n
  apply h
  intro Γ m T d
  apply Classical.byContradiction
  intro bad
  obtain ⟨A,e,j⟩ := support d
  obtain ⟨s,t,g,⟨_,r⟩,⟨_,_,_,a,b⟩,_,_,o⟩ := outputOnSupport e j bad
  exact n ⟨s,t,liftPath e g,⟨_,liftPath e r⟩,⟨_,_,_,e.1 a,e.2 b⟩,_,_,e.2 o⟩

/-- Q043. All specifications with the stated graph condition, including
    multivalued and infinite specifications. -/
theorem postponementSafe (h : ∀ ⦃p⦄, Path P p p true → Safe P p) : EP P :=
  Classical.byContradiction fun n => by
    obtain ⟨_,_,g,r,a,o⟩ := outputRequired n
    exact h g r a o

theorem finite (h : ∀ ⦃p⦄, Path A.spec p p true → Inert A.spec p) : EP A.spec := by
  exact finiteSafe (fun _ g => safeOfInert (h g))

theorem obstruction (e : In A P) (h : D A.spec Γ m T) (bad : ¬ Final P Γ m T) :
    Obstruction A.spec := by
  obtain ⟨s,t,g,r,a,_⟩ := outputOnSupport e h bad
  exact ⟨s,t,g,r,a⟩

theorem required (h : ¬ EP P) : Obstruction P := by
  obtain ⟨s,t,g,r,a,_⟩ := outputRequired h
  exact ⟨s,t,g,r,a⟩

/-- Historical expansion postponement under the graph hypothesis of Q034.
    There are no further restrictions on the type specification. -/
theorem postponement (h : ∀ ⦃p⦄, Path P p p true → Inert P p) : EP P :=
  Classical.byContradiction fun n => by
    obtain ⟨_,_,g,r,a⟩ := required n
    exact h g r a

end FrontierResearch.InertModel
