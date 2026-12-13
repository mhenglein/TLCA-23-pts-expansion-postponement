import FrontierResearch.ClosedIdentityControl

/-! Compare an R assignment with an ordinary one on the same subject.
    The product domains and the length of the chain on the left are literal. -/
namespace FrontierResearch.OneEntry.Same
open Tm Label Regular Uniqueness SortPaths
open Identity (Q Rules)

variable {Γ : List Term} {A B X Y C M T U V : Term} {s t p : Label}

inductive Tail (s t : Label) : Term → Term → Prop where
  | endAt : Tail s t (sort s) (sort t)
  | next {A B C : Term} : Tail s t B C → Tail s t (pi A B) (pi A C)

theorem Tail.sub (h : Tail s t T U) (σ : Nat → Term) :
    Tail s t (T.sub σ) (U.sub σ) := by
  induction h generalizing σ with
  | endAt => exact .endAt
  | next _ i => exact .next (i _)

/-- The components of the domain may reduce. Use exactly the same
    reduction for the domain of the second type. -/
theorem Tail.red (h : Tail s t T U) (r : Red T V) :
    ∃ Z, Red U Z ∧ Tail s t V Z := by
  induction h generalizing V with
  | endAt => cases r.fromSort; exact ⟨_,.refl,.endAt⟩
  | next _ i =>
    obtain ⟨_,_,rfl,l,k⟩ := r.pi_inv
    obtain ⟨_,v,w⟩ := i k
    exact ⟨_,.pi l v,.next w⟩

/-- A chain ending at a can only use old domains and domains of sort
    a. They permit both possible sorts after replacing its last a by b. -/
theorem Tail.form (h : Tail a b T U) (d : R Q Γ T (sort p)) :
    p = a ∧ (R Q Γ U (sort a) ∨ R Q Γ U (sort b)) := by
  induction h generalizing Γ p with
  | endAt =>
    cases view (Subject.sound d) with
    | ax h l =>
      cases sortEq l
      cases h
      exact ⟨rfl,.inr ((valid d).sorts Ax.second)⟩
  | next _ i =>
    obtain ⟨_,_,x,y,r⟩ := Pair.form d
    obtain ⟨rfl,z⟩ := i y
    cases r with
    | self =>
      refine ⟨rfl,.inl ?_⟩
      rcases z with k | k
      · exact .prod x k Rules.self
      · exact .prod x k (Rules.keep Rule.outer)
    | keep j =>
      cases j
      refine ⟨rfl,?_⟩
      rcases z with k | k
      · exact .inl (.prod x k (Rules.keep Rule.left))
      · exact .inr (.prod x k (Rules.keep Rule.right))

def Compare (Γ : List Term) (M T V : Term) :=
  Conv T V ∨ ∃ s t U, Tail s t T U ∧ Conv U V ∧ (s = a → t = b → R Q Γ M U)

theorem Compare.change (h : Compare Γ M T V) (l : Red T X) (r : Conv V Y) :
    Compare Γ M X Y := by
  rcases h with h | ⟨s,t,U,p,q,w⟩
  · exact .inl ((Conv.red l).symm.trans (h.trans r))
  obtain ⟨_,k,j⟩ := p.red l
  exact .inr ⟨_,_,_,j,(Conv.red k).symm.trans (q.trans r),
    fun i n => .reduce rfl (w i n) k⟩

theorem Compare.ends (h : Compare Γ M (sort a) (sort b)) : R Q Γ M (sort b) := by
  rcases h with h | ⟨_,_,_,p,q,w⟩
  · cases sortEq h
  cases p
  cases sortEq q
  exact w rfl rfl

theorem Compare.lambda (h : Compare (A :: Γ) M B V) (d : R Q Γ (pi A B) (sort p)) :
    Compare Γ (lam A M) (pi A B) (pi A V) := by
  rcases h with h | ⟨_,_,_,z,c,k⟩
  · exact .inl (piCod _ h)
  refine .inr ⟨_,_,_,.next z,piCod _ c,?_⟩
  rintro rfl rfl
  rcases (Tail.form (.next z) d).2 with y | y <;> exact .abs (k rfl rfl) y

theorem Compare.apply (h : Compare Γ M (pi A B) (pi X Y)) (v : R Q Γ C A) :
    Compare Γ (app M C) (B.inst C) (Y.inst C) := by
  rcases h with h | ⟨_,_,_,z,c,k⟩
  · exact .inl (convSub (piParts h).2 _)
  cases z with
  | next w => exact .inr ⟨_,_,_,w.sub _,convSub (piParts c).2 _,fun i j => .app (k i j) v⟩

end FrontierResearch.OneEntry.Same
