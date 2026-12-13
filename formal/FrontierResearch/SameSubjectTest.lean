import FrontierResearch.SameSubjectProduct

namespace FrontierResearch.OneEntry.Same
open Tm Label Regular Uniqueness SortPaths
open Identity (Q Rules Answer)
open HeadCall (CanType)

variable {Γ : List Term} {A B X Y M T U V : Term} {s t : Label}

private theorem constant (h : R Q Γ M T)
    (c : (∃ s, M = sort s) ∨ (∃ A B, M = pi A B)) : ∃ s, T = sort s := by
  induction h with
  | ax | prod => exact ⟨_,rfl⟩
  | @wk _ m _ _ _ _ _ i _ =>
    have d : (∃ s, m = sort s) ∨ (∃ A B, m = pi A B) := by
      cases m with
      | sort => exact .inl ⟨_,rfl⟩
      | pi => exact .inr ⟨_,_,rfl⟩
      | _ => rcases c with ⟨_,h⟩ | ⟨_,_,h⟩ <;> cases h
    obtain ⟨_,rfl⟩ := i d
    exact ⟨_,rfl⟩
  | reduce _ _ l i =>
    obtain ⟨_,rfl⟩ := i c
    exact ⟨_,l.fromSort⟩
  | conv bad => cases bad
  | _ => rcases c with ⟨_,h⟩ | ⟨_,_,h⟩ <;> cases h

/-- The ordinary proof may change the assigned type at every step.
    Only the R derivation fixes the domains in the alternative chain. -/
theorem compare (x : R Q Γ M T) (y : D Q Γ M U) : Compare Γ M T U := by
  induction M generalizing Γ T U with
  | var =>
    cases view (Subject.sound x) with
    | varAt i v =>
      cases view y with
      | varAt j w =>
        cases lookupEq i j
        exact .inl (v.symm.trans w)
  | sort =>
    obtain ⟨_,rfl⟩ := constant x (.inl ⟨_,rfl⟩)
    cases view y with
    | ax i v =>
      exact .inr ⟨_,_,_,.endAt,v,fun _ _ => (valid x).sorts i⟩
  | pi A B l r =>
    obtain ⟨_,rfl⟩ := constant x (.inr ⟨_,_,rfl⟩)
    cases view y with
    | prod d e j w =>
      refine .inr ⟨_,_,_,.endAt,w,?_⟩
      rintro rfl rfl
      exact form (fun u v => (l u v).ends) (fun u v => (r u v).ends) x (.prod d e j)
  | lam _ _ _ i =>
    obtain ⟨_,_,l,m,d⟩ := Repair.generation x
    cases view y with
    | abs h _ r => exact ((i m h).lambda d).change l r
  | app _ _ i _ =>
    obtain ⟨_,_,f,z,l⟩ := Pair.appInv x
    cases view y with
    | app g _ r => exact ((i f g).apply z).change l r

theorem promote (x : R Q Γ M (sort a)) (y : D Q Γ M (sort b)) :
    R Q Γ M (sort b) := (compare x y).ends

theorem exactB (x : R Q Γ M T) (y : D Q Γ M (sort b)) :
    R Q Γ M (sort b) := by
  obtain ⟨s,d⟩ := ProductHead.someSort x y
  have w := kinds d y
  cases s with
  | old _ => exact ((w.mp trivial) : False).elim
  | a => exact promote d y
  | b => exact d

/-- The convertible representative is itself above M, so ordinary
    reduction supplies the second sorting without changing M. -/
theorem below (x : R Q Γ M T) (y : R Q Γ Y (sort b)) (r : Red Y M) :
    R Q Γ M (sort b) := exactB x (Subject.reduction (Subject.sound y) r)

theorem typedJoin (l : Red X M) (r : Red Y M) (h : R Q Γ M T) (y : R Q Γ Y (sort b)) :
    ∃ Z, Red X Z ∧ Red Y Z ∧ R Q Γ Z (sort b) := ⟨_,l,r,below h y r⟩

theorem reverse (d : R Q [] (Identity.call X Y) T)
    (y : R Q [] Y (sort b)) (r : Red Y X) :
    R Q [] X (sort b) ∧ CanType Q [] (Identity.after X) := by
  have k : R Q [] X (sort b) := by
    rcases Identity.original d with h | h
    · exact below h y r
    · exact h
  exact ⟨k,(Identity.exactOnCall d).mp ⟨_,.refl,k⟩⟩

end FrontierResearch.OneEntry.Same
