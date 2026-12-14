import FrozenCase
import FrozenActual

namespace FrontierResearch.Frozen
open Tm Regular
open NormalTelescope (applyConv)
open Uniqueness (piParts)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {G Γ Δ Z : List (Tm S)} {s t : S} {A B X Y T U V W F : Tm S}
  {u v a b c f g h n r x y z m : Tm S} {σ τ : Nat → Tm S} {i j l : Nat}
open Uniqueness (view)
open ResidualCall (Source Site call reflMap)
variable {H : Source S} {d M N : Tm S} {ρ : Nat → Nat} {p q o : S}

open ReturnSite (input lhs rhs argument first second actual place)
open FreshApplied (Fresh)
variable {e : S} {L : Tm S}
open NormalTelescope (Rules dummy dummySort)
open ReturnSite (slot useId guardAt readAt)

/-- Start from any failure with a permanently untypable contractum.
    The constructed call is new. Its argument is a single variable. -/
theorem transfer (r : Rules P e) (h : ReturnSite.SourceData P e) : Test P e := by
  obtain ⟨Γ, L, U, z, l, d, x, _, no⟩ := h
  apply build r l d x no
  rw [after]
  exact rigidLoss r l x no rfl

theorem interiorTest (r : Rules P e) {lo : Nat} (h : InteriorSupply.Test P e lo) :
    Test P e :=
  transfer r (ReturnSite.ofInterior r h)

theorem universal :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Test NormalTelescope.system none :=
  ⟨fun h => interiorTest NormalTelescope.rules ((InteriorSupply.universalTest 0).mp h),
   fun t h => failed t (NormalTelescope.systemEP h)⟩

theorem star : ¬ EP Delay.P ↔ Test Delay.P () :=
  ⟨fun h => interiorTest NormalTelescope.starRules ((InteriorSupply.starTest 0).mp h), failed⟩

end FrontierResearch.Frozen
