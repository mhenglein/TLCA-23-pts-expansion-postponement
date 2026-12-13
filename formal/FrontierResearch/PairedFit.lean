import FrontierResearch.PairedSort
import FrontierResearch.SortTransfer

namespace FrontierResearch.PairedFit
open Tm Regular SortPaths SortTransfer PairedSort FamilyRoute
universe u
variable {S : Type u} {P : Spec S}

/-- Demand a fallback only when the exact sort test and the test
    allowing reducts both leave a possible obstruction. -/
def Guard (P : Spec S) :=
  ∀ {p q a b s}, Route P (Start P) p q → Path P p q s →
    ¬ Inert P s → P.rule a q b → ∃ c, P.rule a p c

theorem weaker (h : Safe P) : Guard P := fun r _ _ u => h r u

theorem fit (guard : Guard P) : Companion.Fit P := by
  intro Γ b U V p q s t _ d f e rule
  by_cases ok : Repaired P Γ U q
  · obtain ⟨_,k,a⟩ := ok
    exact ⟨_,_,_,k,a,rule⟩
  have g := Subject.sound f
  obtain ⟨_,l,r⟩ := e.symm.join
  have route := toRules (trace d l (Subject.reduction g r) (fun k => ok ⟨_,.refl,k⟩))
  obtain ⟨_,path,bad⟩ := diagonal (valid d) (Subject.sound d) g e.symm ok
  obtain ⟨_,fallback⟩ := guard route path bad.activeBelow rule
  exact ⟨_,_,_,.refl,d,fallback⟩

/-- Pointwise equivalence. No appeal to the test in larger specifications. -/
theorem criterion (h : Guard P) : EP P ↔ Pair.Test P :=
  ⟨Pair.necessary, fun t => Companion.sufficient t (fit h)⟩

namespace Test

inductive Level
  | c | i | p | u | q | d | o
open Level

inductive Ax : Level → Level → Prop
  | ci : Ax c i
  | cp : Ax c p
  | pu : Ax p u
  | fresh : Ax d o

inductive Ru : Level → Level → Level → Prop
  | pp : Ru p p p
  | pu : Ru p u p
  | ii : Ru i i q
  | oq : Ru o q p

def spec : Spec Level := ⟨Ax,Ru⟩

theorem oldFails : ¬ Safe spec := by
  have j : Joint spec p i := .ax Ax.cp Ax.ci
  have a : Start spec p q :=
    ⟨(fun e => by cases e), ⟨_,_,_,Ax.pu,Ru.pu⟩, .prod Ru.pp Ru.ii j j⟩
  intro h
  obtain ⟨_,r⟩ := h (.base a) Ru.oq
  cases r

private theorem endRight {x s} (h : Path spec x i s) : x = i := by
  cases h with
  | stop => rfl
  | left _ _ r | right _ _ r => cases r

private theorem endLeft {x s} (h : Path spec i x s) : i = x := by
  cases h with
  | stop => rfl
  | left _ r | right _ r => cases r

/-- From distinct results exactly one rule has result q. Its two
    inputs are i, which is neither an input to a p-rule nor a result. -/
theorem same {x y s} (h : Path spec x y s) : x = y := by
  cases h with
  | stop => rfl
  | left _ a b _ _ t | right _ a b _ _ t =>
    cases a <;> cases b <;>
      first | rfl | cases endRight t | cases endLeft t

theorem passes : Guard spec := by
  intro x y a b s _ path _ r
  cases same path
  exact ⟨_,r⟩

/-- The unmatched rule can actually form a closed product. -/
theorem inhabited :
    let T : Tm Level := pi (sort c) (sort c)
    R spec [] T (sort p) ∧ R spec [] T (sort q) ∧
    R spec [] (pi (sort d) T) (sort p) ∧ ¬ ∃ s, spec.rule o p s := by
  have a : R spec [] (sort c) (sort p) := .ax Ax.cp
  have b : R spec [] (sort c) (sort i) := .ax Ax.ci
  have w : R spec [] (sort d) (sort o) := .ax Ax.fresh
  have k := Has.prod b (.wk b b) Ru.ii
  refine ⟨.prod a (.wk a a) Ru.pp,k,.prod w (.wk k w) Ru.oq,?_⟩
  rintro ⟨_,r⟩
  cases r

theorem strict : ¬ Safe spec ∧ Guard spec ∧ (EP spec ↔ Pair.Test spec) :=
  ⟨oldFails, passes, criterion passes⟩

end Test
end FrontierResearch.PairedFit
