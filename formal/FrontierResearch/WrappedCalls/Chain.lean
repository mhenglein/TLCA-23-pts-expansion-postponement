import FrontierResearch.WrappedCalls.Descent
import FrontierResearch.WrappedCalls.Provenance

namespace FrontierResearch.WrappedCalls.Chain
open Tm Projection Supply Occurrence Descent Provenance Regular Uniqueness
universe u
variable {S : Type u} {m n a T X Y : Tm S} {P : Spec S} {Γ : List (Tm S)}

private theorem input (h : Feed m a n) (d : D P Γ m T) : ∃ A, D P Γ a A := by
  induction h generalizing T with
  | root => cases view d with | app _ p _ => exact ⟨_,p⟩
  | left _ ih => cases view d with | app f _ _ => exact ih f

/-- The side sequence does not enter a binder in the product. Its
    context stays unchanged even when the original choices went deeper. -/
theorem sorted (d : D P Γ m T) (g : Need Y m) :
    ∃ A s, D P Γ (ident Y) A ∧ Conv A (arrow Y) ∧ D P Γ Y (sort s) := by
  obtain ⟨_,_,_,h,f,_⟩ := g
  obtain ⟨_,k⟩ := input f (Subject.reduction d h.red)
  cases view k with
  | abs _ p _ =>
    obtain ⟨_,z⟩ := domain p
    exact ⟨_,_,k,identityType k,z⟩

/-- Classical choice is used only to exhibit a sequence from
    failure of accessibility. -/
theorem infinite {α : Type u} {r : α → α → Prop} {x : α} (d : ¬ Acc r x) :
    ∃ f : Nat → α, f 0 = x ∧ ∀ i, r (f (i+1)) (f i) := by
  let V := {y // ¬ Acc r y}
  have next : ∀ y : V, ∃ z : V, r z.val y.val := by
    intro y
    apply Classical.byContradiction
    intro no
    apply y.property
    constructor
    intro z h
    exact Classical.byContradiction fun k => no ⟨⟨z,k⟩,h⟩
  let f : Nat → V := Nat.rec ⟨x,d⟩ (fun _ y => Classical.choose (next y))
  exact ⟨fun n => (f n).val,rfl,fun n => Classical.choose_spec (next (f n))⟩

/-- Every tail forces a side sequence of active identity supplies.
    Each supplied annotation starts an infinite projected sequence.
    That projection is auxiliary and can follow Y when it differs from X. -/
theorem necessary (W : Nat → Tm S) (g : D P Γ (W 0) T)
    (c : ∀ i, Move true (W (i+1)) (W i)) (n : Nat) :
    ∃ j Δ, ∃ F : Nat → Tm S, n ≤ j ∧ F 0 = W j ∧
      ∀ i, Active (F (i+1)) (F i) ∧
        (∃ A s, D P Δ (ident (F (i+1))) A ∧ Conv A (arrow (F (i+1))) ∧
          D P Δ (F (i+1)) (sort s)) ∧
        ∃ V : Nat → Tm S, V 0 = F (i+1) ∧ ∀ k, Project (V (k+1)) (V k) := by
  obtain ⟨j,p,r⟩ := equalCase W g c n
  obtain ⟨F,e,f⟩ := infinite r
  have t : ∀ k, Typed P (W k) := by
    intro k
    induction k with
    | zero => exact ⟨_,_,g⟩
    | succ i ih => exact nextTyped ih (c i)
  obtain ⟨Δ,_,w⟩ := t j
  have u : ∀ i, ∃ A, D P Δ (F i) A := by
    intro i
    induction i with
    | zero => rw [e]; exact ⟨_,w⟩
    | succ i ih =>
      obtain ⟨_,d⟩ := ih
      obtain ⟨_,_,_,_,m⟩ := sorted d (f i).1.need
      exact ⟨_,m⟩
  refine ⟨j,Δ,F,p,e,?_⟩
  intro i
  obtain ⟨_,d⟩ := u i
  exact ⟨(f i).1,sorted d (f i).1.need,infinite (f i).2⟩

end FrontierResearch.WrappedCalls.Chain
