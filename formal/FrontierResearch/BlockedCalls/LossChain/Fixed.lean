import FrontierResearch.BlockedCalls.Full

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

def Run (P : Spec S) (Γ : List (Tm S)) (r : Tm S → Tm S → Prop) :=
  ∃ W : Nat → Tm S, (∃ T, D P Γ (W 0) T) ∧ ∀ i, r (W (i+1)) (W i)

theorem SplitChild (h : Split P Γ L b Y) :
    (∃ s, D P Γ Y (sort s)) ∧ Fails Y := by
  obtain ⟨_,t⟩ := h.typed
  refine ⟨?_,h.supplied,h.ready,h.missing⟩
  cases view t with
  | app _ a _ => cases view a with | abs _ p _ => exact domain p

/-- The failing child is sorted even if the starting prefix is untyped. -/
theorem child (g : Loss P Γ Y m) :
    (∃ s, D P Γ Y (sort s)) ∧ Fails Y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,w⟩ := g
  exact SplitChild w

/-- The fixed context is the very context of the given redex. -/
theorem fixed :
    Run P Γ (Loss P Γ) ↔ ∃ Y T, D P Γ Y T ∧ Fails Y := by
  constructor
  · rintro ⟨W,_,p⟩
    obtain ⟨⟨_,d⟩,f⟩ := child (p 0)
    exact ⟨_,_,d,f⟩
  rintro ⟨m,T,g,f⟩
  obtain ⟨W,e,k⟩ := infiniteLoss g f
  exact ⟨W,⟨T,by rwa [e]⟩,k⟩

theorem singleRedex :
    Run P Γ (Loss P Γ) ↔ ∃ L b Y, Split P Γ L b Y := by
  constructor
  · rintro ⟨W,_,p⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,w⟩ := p 0
    exact ⟨_,_,_,w⟩
  rintro ⟨_,_,_,w⟩
  obtain ⟨⟨_,d⟩,f⟩ := SplitChild w
  exact fixed.mpr ⟨_,_,d,f⟩

end FrontierResearch.BlockedCalls.LossChain
