import FrontierResearch.StationaryArgumentApply

namespace FrontierResearch.ArgumentCriterion
open Tm Regular Repair PrefixCalls VariableArgument StationaryArgument
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {a b f A B Y : Tm S} {σ τ : Nat → Tm S} {k : Nat}

def Ready (a : Tm S) := ∃ b, Walk 0 a b ∧ Inert b

/-- It suffices to track some reduct of the assigned type. -/
def Transfer (a : Tm S) :=
  ∀ {B Y}, Change B Y → ∃ U, Change (B.inst a) U ∧ Red (Y.inst a) U

private theorem shift (h : ∀ i, Walk k (σ i) (τ i)) :
    ∀ i, Walk (k+1) (lift σ i) (lift τ i) := by
  rintro (_|i)
  · exact .nil
  simp only [lift, ren_as_sub]
  exact (h i).sub (fun j g => ⟨_,Nat.succ_le_succ g,rfl⟩)

theorem point (m : Tm S) (h : ∀ i, Walk k (σ i) (τ i)) :
    Walk k (m.sub σ) (m.sub τ) := by
  induction m generalizing σ τ k with
  | var => exact h _
  | sort => exact .nil
  | lam _ _ i j => exact .lam (i h) (j (shift h))
  | pi _ _ i j => exact .pi (i h) (j (shift h))
  | app _ _ i j => exact .app (i h) (j h)

/-- When crossing a product, keep its domain at the original substitution.
    Only at the final path do we move every image to an inert term. -/
theorem simultaneous (c : Change B Y) (h : ∀ i, Walk 0 (σ i) (τ i))
    (t : ∀ i, Inert (τ i)) :
    ∃ U, Change (B.sub σ) U ∧ Red (Y.sub σ) U := by
  induction c generalizing σ τ with
  | @walk B Y w =>
    exact ⟨_,.walk ((point B h).trans (StationaryArgument.walk w (initial t))), (point Y h).red⟩
  | under _ i =>
    have p : ∀ j, Walk 0 (lift σ j) (lift τ j) := by
      intro j
      have r := (shift h j).sub (l := 0) (σ := var) (fun i _ => ⟨i,Nat.zero_le _,rfl⟩)
      rwa [sub_id,sub_id] at r
    obtain ⟨_,g,l⟩ := i p (lifted t)
    exact ⟨_,.under g,.pi .refl l⟩

theorem Ready.transfer (h : Ready a) : Transfer a := by
  obtain ⟨b,w,t⟩ := h
  intro B Y c
  apply simultaneous (σ := single a) (τ := single b) c
  · rintro (_|i)
    · exact w
    · exact .nil
  · rintro (_|i)
    · exact t
    · exact variableImage _

theorem Transfer.apply (t : Transfer a) (g : Gets P Γ .tracked f (pi A B))
    (d : Infer P Γ a A) : Gets P Γ .tracked (app f a) (B.inst a) := by
  obtain ⟨_,l,y⟩ := d
  obtain ⟨_,c,z⟩ := g
  obtain ⟨_,_,rfl,u,v⟩ := Change.product c
  obtain ⟨_,x,w⟩ := Conv.join ((Conv.red u).symm.trans (.red l))
  obtain ⟨_,m,n⟩ := t v
  exact ⟨_,m,.reduce rfl (.app (.reduce rfl z (.pi x .refl)) (.reduce rfl y w)) n⟩

theorem Ready.ren (h : Ready a) (ρ : Nat → Nat) : Ready (a.ren ρ) := by
  obtain ⟨b,w,t⟩ := h
  refine ⟨_,?_,t.ren ρ⟩
  rw [ren_as_sub,ren_as_sub]
  exact w.sub (fun i _ => ⟨_,Nat.zero_le _,rfl⟩)

end FrontierResearch.ArgumentCriterion
