import FrontierResearch.ExtraArgument.Fixed.Returns

namespace FrontierResearch.ExtraArgument.Fixed
open Tm Regular Uniqueness Repair
open BareResult (Bare)

variable {Γ : List T} {U m A B X : T} {p : S}

def NonApp (m : T) := ∀ {f a}, m ≠ app f a

private theorem literal {s : S} (h : Infer Θ Γ m X) (y : D Θ Γ X (sort p))
    (c : Conv (sort s) X) : ∃ Y, Conv X Y ∧ R Θ Γ m Y ∧ R Θ Γ Y (sort p) := by
  obtain ⟨_,d,k⟩ := h
  have a := Subject.reduction y (NF.sort.down c.symm)
  cases view a with
  | ax l j =>
    cases sortEq j
    exact ⟨_,c.symm,.reduce rfl k (NF.sort.down (c.trans (.red d)).symm),(valid k).sorts l⟩

/-- At a non-application, ordinary sorting of the assigned type can
    be recovered at e or q. In the lambda case go back to its product
    before any final reductions. -/
theorem body (v : Prior Γ) (w : NonApp m) (d : D Θ Γ m X) (h : Infer Θ Γ m X)
    (y : D Θ Γ X (sort p)) (s : p = e ∨ p = q) :
    ∃ Y, Conv X Y ∧ R Θ Γ m Y ∧ R Θ Γ Y (sort p) := by
  cases view d with
  | app => exact (w rfl).elim
  | varAt l c =>
    obtain ⟨_,z,k⟩ := transfer v l c y s
    exact ⟨_, c.symm.trans (.red z), .reduce rfl (v.ok.vars l) z, k⟩
  | ax _ c | prod _ _ _ c => exact literal h y c
  | abs =>
    obtain ⟨_,a,t⟩ := h
    obtain ⟨_,_,b,g,k⟩ := generation t
    have c := (Conv.red a).trans (.symm (.red b))
    refine ⟨_,c,.abs g k,?_⟩
    rcases s with rfl | rfl
    · exact alsoE k (related (Subject.sound k) y c.symm (.inl rfl))
    · exact upgrade k ((wants k).mp ⟨_,c.symm,y⟩) .refl k

/-- A binder may introduce any syntactic non-application or a normal
    application. Neither can create a new hidden product obligation. -/
def Stable (m : T) := NonApp m ∨ NF m

theorem stable (u : R Θ Γ U (sort p)) (n : Stable U) : Works Γ U := by
  rcases n with n|n
  · intro d
    refine Classical.byContradiction fun h => ?_
    obtain ⟨_,_,rfl⟩ := (failure u d h).1
    exact n rfl
  · exact unconditional u n

/-- Every lambda body is a non-application. Every domain is stable,
    except in a product with a lambda-free codomain. -/
def Shape : T → Prop
  | .app f a => Shape f ∧ Shape a
  | .pi A B => Shape A ∧ (Bare B ∨ (Stable A ∧ Shape B))
  | .lam A b => Shape A ∧ Stable A ∧ Shape b ∧ NonApp b
  | _ => True

def Bodies : T → Prop
  | .app f a | .pi f a => Bodies f ∧ Bodies a
  | .lam A b => Bodies A ∧ Bodies b ∧ NonApp b
  | _ => True

theorem shape (n : NF m) (b : Bodies m) : Shape m := by
  induction n with
  | var | sort => trivial
  | app _ _ _ i j => exact ⟨i b.1, j b.2⟩
  | pi a _ i j => exact ⟨i b.1, .inr ⟨.inr a, j b.2⟩⟩
  | lam a _ i j => exact ⟨i b.1, .inr a, j b.2.1, b.2.2⟩

open PairWitness (nodes)

private theorem atom (l : nodes m < 3) : Shape m ∧ NonApp m ∧ NF m ∧ NonLam m := by
  have k := leaf l
  cases k with
  | sort | var => exact ⟨trivial, (by intro _ _ z; cases z), (by constructor), (by intro _ _ z; cases z)⟩
  | app a b | prod a b =>
    have z := splitNodes (n := 1) l
    cases a <;> simp [nodes] at z

private theorem short (l : nodes m < 5) : Shape m ∧ Stable m := by
  cases m with
  | var | sort => exact ⟨trivial, .inl (by intro _ _ z; cases z)⟩
  | pi a b =>
    have z := splitNodes (A := a) (B := b) (n := 3) l
    exact ⟨⟨(atom z.1).1,.inl (leaf z.2)⟩,.inl (by intro _ _ v; cases v)⟩
  | lam a b =>
    have z := splitNodes (A := a) (B := b) (n := 3) l
    exact ⟨⟨(atom z.1).1,.inl (atom z.1).2.1,(atom z.2).1,(atom z.2).2.1⟩,.inl (by intro _ _ v; cases v)⟩
  | app a b =>
    have z := splitNodes (A := a) (B := b) (n := 3) l
    refine ⟨⟨(atom z.1).1,(atom z.2).1⟩,.inr ?_⟩
    exact .app (atom z.1).2.2.1 (atom z.2).2.2.1 (atom z.1).2.2.2

private theorem side (d : D Θ Γ m (sort p)) (l : nodes m < 7) : Shape m := by
  cases m with
  | var | sort => trivial
  | lam => exact (SortPaths.noLambda d).elim
  | app a b =>
    have z := splitNodes (A := a) (B := b) (n := 5) l
    exact ⟨(short z.1).1,(short z.2).1⟩
  | pi a b =>
    have z := splitNodes (A := a) (B := b) (n := 5) l
    exact ⟨(short z.1).1,.inr ⟨(short z.1).2,(short z.2).1⟩⟩

theorem smallShape (d : D Θ Γ (pi A B) (sort p)) (l : nodes (pi A B) < 9) :
    Shape (pi A B) := by
  have z := splitNodes (A := A) (B := B) (n := 7) l
  obtain ⟨_,x⟩ := domain d
  obtain ⟨_,y⟩ := codomain d
  refine ⟨side x z.1,?_⟩
  by_cases k : nodes A < 5
  · exact .inr ⟨(short k).2,side y z.2⟩
  · rw [nodes] at l
    exact .inl (leaf (by omega))

end FrontierResearch.ExtraArgument.Fixed
