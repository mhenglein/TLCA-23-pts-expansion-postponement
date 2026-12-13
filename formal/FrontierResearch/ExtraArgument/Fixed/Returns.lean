import FrontierResearch.ExtraArgument.Fixed.Prefix

/-! Products with any number of projections. Applications may reduce,
    variables may refer to local binders, and the prefix need not normalize. -/
namespace FrontierResearch.ExtraArgument.Fixed
open Tm Regular Uniqueness Repair
open HeadCall (CanType)
open PairWitness (nodes)
open BareResult (Bare)
universe u
variable {Γ : List T} {m U X A B f a : T} {p : S}

/-- Each abstraction immediately returns a variable, possibly its own. -/
inductive Returns : T → Prop where
  | var {i : Nat} : Returns (.var i)
  | sort {s : S} : Returns (.sort s)
  | pi {A B : T} : Returns A → Returns B → Returns (.pi A B)
  | app {f a : T} : Returns f → Returns a → Returns (.app f a)
  | proj {s : S} {i : Nat} : s = r ∨ s = e → Returns (.lam (.sort s) (.var i))

private theorem finish (h : Returns f) (k : Returns a) (n : NF f) (t : NF a) :
    ∃ X, Red (app f a) X ∧ Returns X ∧ NF X := by
  by_cases z : NonLam f
  · exact ⟨_,.refl,.app h k,.app n t z⟩
  cases h with
  | @proj s i _ =>
    cases i with
    | zero => exact ⟨_,.beta,k,t⟩
    | succ i => exact ⟨_,.beta,.var,.var⟩
  | _ => exact (z (by intro _ _ b; cases b)).elim

theorem Returns.normalizes (h : Returns m) : ∃ X, Red m X ∧ Returns X ∧ NF X := by
  induction h with
  | var => exact ⟨_,.refl,.var,.var⟩
  | sort => exact ⟨_,.refl,.sort,.sort⟩
  | proj a => exact ⟨_,.refl,.proj a,.lam .sort .var⟩
  | pi _ _ i j =>
    obtain ⟨_,l,k,n⟩ := i
    obtain ⟨_,u,v,t⟩ := j
    exact ⟨_,.pi l u,.pi k v,.pi n t⟩
  | app _ _ i j =>
    obtain ⟨_,l,k,n⟩ := i
    obtain ⟨_,u,v,t⟩ := j
    obtain ⟨_,d,m',z⟩ := finish k v n t
    exact ⟨_,(Red.app l u).trans d,m',z⟩

theorem unconditional (u : R Θ Γ U (sort p)) (n : NF U) : Works Γ U := by
  intro d
  obtain ⟨_,_,l⟩ := reaches d
  cases n.frozen l.red
  exact direct u d

theorem Returns.infer (h : Returns m) (n : NF m) (g : Prior Γ) (d : D Θ Γ m X) :
    Infer Θ Γ m X := by
  induction h generalizing Γ X with
  | var => exact Bare.var.infer g.ok d
  | sort => exact Bare.sort.infer g.ok d
  | proj w => exact projection g w d
  | pi _ _ i j =>
    cases n with
    | pi na nb =>
      cases view d with
      | prod x y w c =>
        have a := exactSort (i na g x)
        have b := exactSort (j nb (g.more a (unconditional a na)) y)
        exact ⟨_,NF.sort.down c.symm,.prod a b w⟩
  | app _ _ i j =>
    cases n with
    | app na nb _ =>
      cases view d with
      | app x y c => exact applyAny (i na g x) (j nb g y) c

theorem covered (u : R Θ Γ U (sort p)) (v : Prior Γ)
    (l : Red U (pi A B)) (h : Returns (pi A B)) : Works Γ U := by
  intro d
  obtain ⟨_,t,j,n⟩ := h.normalizes
  have y := Subject.reduction (ordinaryProduct u d l) t
  exact (Early.demand gate u).mpr ⟨_, l.trans t, exactSort (j.infer n v y)⟩

theorem sevenReturns : Returns seven := .pi .sort (.app .var (.proj (.inl rfl)))

/-- Either there is no exposure, or a single reachable product has a
    usable shape or an arbitrary R assignment. -/
def Good (Γ : List T) (U : T) :=
  (∃ A B, Red U (pi A B)) →
    ∃ A B, Red U (pi A B) ∧ (Returns (pi A B) ∨ CanType Θ Γ (pi A B))

theorem good (u : R Θ Γ U (sort p)) (v : Prior Γ) (h : Good Γ U) : Works Γ U := by
  intro d
  obtain ⟨_,_,l⟩ := reaches d
  obtain ⟨_,_,b,c|t⟩ := h ⟨_,_,l.red⟩
  · exact covered u v b c d
  · exact (criterion u d).mpr ⟨_,_,b,t⟩

/-- A failure at a declaration over an older, successful prefix. -/
def FirstFailure (Γ : List T) :=
  ∃ Δ U Ξ, Γ = Ξ ++ U :: Δ ∧ Prior Δ ∧ R Θ Δ U E ∧ Ordinary Δ U ∧ ¬ Answer Δ U ∧
    (∃ f a, U = app f a) ∧ (∃ A B, Red U (pi A B)) ∧
    ∀ A B, Red U (pi A B) → D Θ Δ (pi A B) (sort q) ∧
      ¬ CanType Θ Δ (pi A B) ∧ ¬ Returns (pi A B) ∧ 7 ≤ nodes (pi A B)

theorem firstFailure (v : Valid Θ .only Γ) (bad : ¬ Prior Γ) : FirstFailure Γ := by
  induction Γ with
  | nil => exact (bad ⟨v,by intro _ _ l; cases l⟩).elim
  | cons U Γ ih =>
    obtain ⟨_,u⟩ := ProductHead.previous (v.vars .zero)
    by_cases t : Prior Γ
    · have nw : ¬ Works Γ U := fun h => bad (t.more u h)
      have d : Ordinary Γ U := Classical.byContradiction (fun no => nw (fun a => (no a).elim))
      have h : ¬ Answer Γ U := fun z => nw (fun _ => z)
      obtain ⟨app',e',ex,_⟩ := failure u d h
      obtain ⟨_,_,l⟩ := reaches d
      refine ⟨Γ,U,[],rfl,t,e',d,h,app',⟨_,_,l.red⟩,?_⟩
      intro A B r'
      obtain ⟨x,y,z⟩ := ex _ _ r'
      exact ⟨x,y,fun k => h (covered u t r' k d),z⟩
    · obtain ⟨Δ,A,Ξ,eq,y⟩ := ih (valid u) t
      exact ⟨Δ,A,U :: Ξ,congrArg (List.cons U) eq,y⟩

theorem Prior.answer (h : Prior Γ) (d : D Θ Γ N X) : CanType Θ Γ N := by
  obtain ⟨_,_,t⟩ := projection h (.inl rfl) d
  exact ⟨_,t⟩

theorem context (v : Valid Θ .only Γ)
    (g : ∀ Δ U Ξ, Γ = Ξ ++ U :: Δ → Good Δ U) (d : D Θ Γ N X) : CanType Θ Γ N := by
  suffices t : Prior Γ from t.answer d
  refine Classical.byContradiction fun bad => ?_
  obtain ⟨Δ,U,Ξ,eq,_,_,_,_,_,r',l⟩ := firstFailure v bad
  obtain ⟨A,B,b,c|c⟩ := g Δ U Ξ eq r'
  · exact (l A B b).2.2.1 c
  · exact (l A B b).2.1 c

/-- A failed seven-node test forces an actual failure strictly earlier. -/
theorem priorFailure (u : R Θ Γ (start U) E) (h : ¬ Answer Γ (start U)) :
    FirstFailure Γ :=
  firstFailure (valid u) (fun t => h (covered u t (step U).red sevenReturns (ordinaryStart u)))

theorem iffFailure : (¬ ∀ (I : Type u) (P : Spec I), EP P) ↔ ∃ Γ, FirstFailure Γ := by
  constructor
  · intro b
    obtain ⟨_,_,u,_,h,_⟩ := inherited b
    exact ⟨_,priorFailure u h⟩
  · rintro ⟨_,_,_,_,_,_,u,⟨_,d⟩,h,_⟩ a
    exact h (Early.termCriterion.mp a ((valid u).extend u) d)

end FrontierResearch.ExtraArgument.Fixed
