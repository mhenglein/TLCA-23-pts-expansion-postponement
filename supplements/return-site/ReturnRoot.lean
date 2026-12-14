import ReturnEdge
import ReturnBridge

namespace FrontierResearch.ReturnSite
open Tm Regular
open ContextStep (sh underOne)
open HeadCall (CanType Recover)
open NormalTelescope (Rules)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q s : S}
  {A B T U V L a b c m n z : Tm S}
open NormalTelescope (wrap dummy dummySort)
open ResidualCall (Source Site From Fits Answer Block Failure)
open DomainDescent (Switch Edge)

/-- A second return changes no ambient context between the
    declaration and the new site. The step is in the arrow domain. -/
theorem rootLoop (r : Rules P e) (h : SourceData P e) : Edge P (fixed e) (fixed e) := by
  obtain ⟨Γ, L, U, z, l, d, x, u, no⟩ := h
  obtain ⟨K, a, k, j, v⟩ := split r l d x u no
  exact edge r ⟨Γ, L, z, K, Subject.sound l, a, k, j, v⟩

theorem rootFailure (w : Edge P (fixed e) (fixed e)) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, u, _⟩ := w
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, f⟩ := u
  exact (ResidualCall.redex P).mpr ⟨_, f⟩

theorem rootUniversal :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔
      Edge NormalTelescope.system (fixed none) (fixed none) := by
  have r := NormalTelescope.rules
  exact ⟨fun h => rootLoop r (ofInterior r ((InteriorSupply.universalTest 0).mp h)),
    fun w h => rootFailure w (NormalTelescope.systemEP h)⟩

theorem rootStar : ¬ EP Delay.P ↔ Edge Delay.P (fixed ()) (fixed ()) := by
  have r := NormalTelescope.starRules
  exact ⟨fun h => rootLoop r (ofInterior r ((InteriorSupply.starTest 0).mp h)), rootFailure⟩

end FrontierResearch.ReturnSite
