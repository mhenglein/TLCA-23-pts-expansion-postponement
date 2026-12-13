import FrontierResearch.BlockedCalls.LossChain.Recovery

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

/-- Follow the prescribed sequence, with one choice of translation at
    the start. No later use of a Book on the translated side. -/
theorem follow (W : Nat → Tm S) (w : ∀ i, Loss P Γ (W (i+1)) (W i)) (k : Coat (W 0) X) :
    ∃ Z : Nat → Tm S, Z 0 = X ∧ ∀ i, Blocked (Z (i+1)) (Z i) ∧ Coat (W i) (Z i) := by
  let V := fun i => {x // Coat (W i) x}
  have next : ∀ i, ∀ x : V i, ∃ z : V (i+1), Blocked z.val x.val := by
    intro i x
    obtain ⟨z,f,p⟩ := blocked (w i) x.property
    exact ⟨⟨z,p⟩,f⟩
  let f : ∀ i, V i := Nat.rec ⟨X,k⟩ (fun i x => Classical.choose (next i x))
  exact ⟨fun i => (f i).val,rfl,fun i => ⟨Classical.choose_spec (next i (f i)),(f i).property⟩⟩

open Loop (Term s)
variable {Δ : List Term} {U V : Term}

theorem translate (d : D Delay.P Δ U V) (g : Fails U) :
    ∃ Z : Nat → Term, D Delay.P Δ (Z 0) V ∧ Red (Z 0) U ∧ ¬ Acc Project (Z 0) ∧
      ∀ i, Blocked (Z (i+1)) (Z i) := by
  obtain ⟨X,k,x⟩ := construct d g.1
  obtain ⟨W,e,w⟩ := infiniteLoss d g
  subst U
  obtain ⟨Z,h,z⟩ := follow W w k
  refine ⟨Z,by rwa [h],(z 0).2.erase,?_,fun i => (z i).1⟩
  exact fun a => g.2.2 (coverage (z 0).2 g.2.1 a)

/-- The first edge gives a typed child even with no assumptions on W 0.
    The tail lifts pointwise to an actual Blocked sequence. -/
theorem tail (W : Nat → Term) (w : ∀ i, Loss Delay.P Δ (W (i+1)) (W i)) :
    ∃ Z : Nat → Term, ∀ i, D Delay.P Δ (Z i) s ∧ Red (Z i) (W (i+1)) ∧
      ¬ Acc Project (Z i) ∧ Blocked (Z (i+1)) (Z i) := by
  obtain ⟨⟨_,d⟩,f⟩ := child (w 0)
  obtain ⟨_,k,x⟩ := construct d f.1
  obtain ⟨Z,e,z⟩ := follow (fun i => W (i+1)) (fun i => w (i+1)) k
  have typed : ∀ i, D Delay.P Δ (Z i) s := by
    intro i
    induction i with
    | zero => rw [e]; exact x
    | succ i ih =>
      obtain ⟨_,_,_,_,g⟩ := Chain.sorted ih (z i).1.1.need
      exact g
  refine ⟨Z,fun i => ⟨typed i,(z i).2.erase,?_,(z i).1⟩⟩
  have l := (child (w i)).2
  exact fun a => l.2.2 (coverage (z i).2 l.2.1 a)

theorem sameContext (r : Run Delay.P Δ (Loss Delay.P Δ)) : Run Delay.P Δ Blocked := by
  obtain ⟨W,_,w⟩ := r
  obtain ⟨Z,z⟩ := tail W w
  exact ⟨Z,⟨_,(z 0).1⟩,fun i => (z i).2.2.2⟩

theorem somewhere :
    (∃ Δ, Run Delay.P Δ (Loss Delay.P Δ)) ↔ ∃ Δ, Run Delay.P Δ Blocked := by
  constructor
  · rintro ⟨_,h⟩
    exact ⟨_,sameContext h⟩
  rintro ⟨_,W,⟨_,d⟩,h⟩
  obtain ⟨_,_,F,_,p,_,q⟩ := fromBlocked d (h 0)
  exact ⟨_,F,⟨_,p⟩,q⟩

end FrontierResearch.BlockedCalls.LossChain
