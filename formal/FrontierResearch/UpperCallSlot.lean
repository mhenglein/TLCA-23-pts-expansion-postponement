import FrontierResearch.UpperCallShape

namespace FrontierResearch.UpperCall
open Tm Regular
open Spines (Safe Spine feed expandH)
open FirstGap (Upper Lower)
open Root (Handles)
open Alternating (openLow included)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {p s : S} {A B X T U W J : Tm S}
  {a b c d f g h m x z : Tm S} {args rest : List (Tm S)} {ρ : Nat → Nat} {i k l : Nat}

theorem endChange {J : Spines.Class S} (p : Spine P J Γ T args U) (c : Conv U W) :
    Spine P J Γ T args W := by
  induction p with
  | nil h => exact .nil (h.trans c)
  | cons h d a x _ i => exact .cons h d a x (i c)

theorem lowerDown (p : Spine P (Lower P) Γ T args U) (h : Moves args rest) :
    Spine P (Lower P) Γ T rest U := by
  induction p generalizing rest with
  | nil c => cases h; exact .nil c
  | @cons _ _ _ B _ _ _ c d a l _ i =>
    cases h with
    | cons k g =>
      exact .cons c d (Subject.reduction a k) (Alternating.close P (GapTerm.down k (openLow P l)))
        ((i g).change (Conv.red (Root.arg B k)).symm)

theorem safeDown (h : Safe P (Lower P) Γ T (sort s)) (k : Red T X) :
    Safe P (Lower P) Γ X (sort s) := by
  intro Δ ρ z
  exact sortTest (GapTerm.stable (h z).empty (k.ren _))

/-- The only upper slot precedes a lower list. The domain product
    handles its own R sort. The extraction below gives two lambdas. -/
structure Slot (P : Spec S) (Γ : List (Tm S)) (s : S) (A B f a : Tm S)
    (args : List (Tm S)) (W : Tm S) : Prop where
  prod : R P Γ (pi A B) (sort s)
  safe : Safe P (Lower P) Γ (pi A B) (sort s)
  head : Upper P Γ f (pi A B)
  exactHead : R P Γ f (pi A B)
  actual : Upper P Γ a A
  tail : Spine P (Lower P) Γ (B.inst a) args W
  fail : ¬ Handles P Γ (feed (app f a) args) W

theorem Slot.spine (h : Slot P Γ s A B f a args W) :
    Spine P (Upper P) Γ (pi A B) (a :: args) W :=
  .cons (.red .refl) (Subject.sound h.prod) h.actual.1 h.actual
    (h.tail.mono (fun g => included P g))

theorem Slot.move (h : Slot P Γ s A B f a args W) (p : Red a b) (m : Moves args rest) :
    Slot P Γ s A B f b rest W where
  prod := h.prod
  safe := h.safe
  head := h.head
  exactHead := h.exactHead
  actual := GapTerm.down p h.actual
  tail := (lowerDown h.tail m).change (Conv.red (Root.arg B p)).symm
  fail := fun k => h.fail (expandH k (feedDown (.cons p m) f))

theorem Slot.gaps (h : Slot P Γ s A B f a args W) :
    Pivotal.Gap P ⟨Γ, f, pi A B⟩ ∧ Pivotal.Gap P ⟨Γ, a, A⟩ := by
  apply Pivotal.endpoints
  apply FirstGap.edge
  exact ⟨valid h.prod, h.head, h.actual, fun pass => h.fail (pass h.tail)⟩

end FrontierResearch.UpperCall
