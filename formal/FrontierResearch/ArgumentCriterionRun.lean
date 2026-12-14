import FrontierResearch.ArgumentCriterion

namespace FrontierResearch.ArgumentCriterion
open Tm Regular Repair PrefixCalls VariableArgument
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e : S}
  {T U X Y A B C D E F m a : Tm S}

/-- Finite sequences of changes. A single reflexive change covers zero steps. -/
inductive Run : Tm S → Tm S → Prop
  | one {T U : _} : Change T U → Run T U
  | trans {T U V : _} : Run T U → Run U V → Run T V

theorem Run.sorting (c : Run T U) (d : R P Γ T (sort e)) : R P Γ U (sort e) := by
  induction c with
  | one h => exact h.sorting d
  | trans _ _ i j => exact j (i d)

theorem Run.under (c : Run T U) : Run (pi A T) (pi A U) := by
  induction c with
  | one h => exact .one (.under h)
  | trans _ _ i j => exact .trans i j

theorem Run.project (c : Run T U) (d : Red T X) :
    ∃ V, Run X V ∧ Red U V := by
  induction c generalizing X with
  | one h =>
    obtain ⟨_,g,l⟩ := h.project d
    exact ⟨_,.one g,l⟩
  | trans _ _ i j =>
    obtain ⟨_,g,l⟩ := i d
    obtain ⟨_,k,w⟩ := j l
    exact ⟨_,g.trans k,w⟩

theorem Run.product (c : Run (pi A B) T) :
    ∃ X Y, T = pi X Y ∧ Red A X ∧ Run B Y := by
  generalize z : pi A B = m at c
  induction c generalizing A B with
  | one h =>
    cases z
    obtain ⟨_,_,rfl,l,k⟩ := h.product
    exact ⟨_,_,rfl,l,.one k⟩
  | trans _ _ i j =>
    obtain ⟨_,_,rfl,l,k⟩ := i z
    obtain ⟨_,_,rfl,g,h⟩ := j rfl
    exact ⟨_,_,rfl,l.trans g,k.trans h⟩

/-- A product cannot be an intermediate term on the way to a non-product. -/
theorem Run.walk (c : Run T U) (h : ∀ A B, U ≠ pi A B) : Walk 0 T U := by
  induction c with
  | one p =>
    cases p with
    | walk w => exact w
    | under => exact (h _ _ rfl).elim
  | trans _ q i j =>
    refine (i ?_).trans (j h)
    rintro _ _ rfl
    obtain ⟨_,_,r,_,_⟩ := q.product
    exact h _ _ r

theorem Run.triple (c : Run (pi A (pi B (pi C m))) T)
    (d : Red (pi D (pi E (pi F Probe.V))) T) : Walk 0 m Probe.V := by
  obtain ⟨_,_,rfl,_,c₁⟩ := c.product
  obtain ⟨_,_,eq,_,d₁⟩ := d.pi_inv
  cases eq
  obtain ⟨_,_,rfl,_,c₂⟩ := c₁.product
  obtain ⟨_,_,eq,_,d₂⟩ := d₁.pi_inv
  cases eq
  obtain ⟨_,_,rfl,_,c₃⟩ := c₂.product
  obtain ⟨_,_,eq,_,d₃⟩ := d₂.pi_inv
  cases eq
  cases Probe.neutral d₃
  exact c₃.walk (by intro _ _ h; cases h)

theorem Run.transfer (c : Run T U) (h : Transfer a) :
    ∃ V, Run (T.inst a) V ∧ Red (U.inst a) V := by
  induction c with
  | one g =>
    obtain ⟨_,w,t⟩ := h g
    exact ⟨_,.one w,t⟩
  | trans _ _ i j =>
    obtain ⟨_,p,l⟩ := i
    obtain ⟨_,q,k⟩ := j
    obtain ⟨_,g,w⟩ := q.project l
    exact ⟨_,p.trans g,k.trans w⟩

def Assigned (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ U, Run T U ∧ R P Γ m U

theorem Assigned.apply {f : Tm S} (g : Assigned P Γ f (pi A B))
    (d : Infer P Γ a A) (t : Transfer a) : Assigned P Γ (app f a) (B.inst a) := by
  obtain ⟨_,l,y⟩ := d
  obtain ⟨_,c,z⟩ := g
  obtain ⟨_,_,rfl,u,v⟩ := c.product
  obtain ⟨_,x,w⟩ := Conv.join ((Conv.red u).symm.trans (.red l))
  obtain ⟨_,m,n⟩ := v.transfer t
  exact ⟨_,m,.reduce rfl (.app (.reduce rfl z (.pi x .refl)) (.reduce rfl y w)) n⟩

end FrontierResearch.ArgumentCriterion
