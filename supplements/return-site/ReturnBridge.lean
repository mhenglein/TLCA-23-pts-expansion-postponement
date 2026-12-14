import ReturnLift
import ReturnOnly
import FrontierResearch.InteriorSupplyFinal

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

/-- The rigid call z can have an assignment but not a sorted
    one, even at any future reduct of z. -/
def SourceData (P : Spec S) (e : S) :=
  ∃ (Δ : List (Tm S)) (L U z : Tm S), R P Δ L (sort e) ∧ Red L U ∧ R P Δ z U ∧
    ¬ Recover P Δ U ∧ (∀ ⦃v T s⦄, Red z v → R P Δ v T → R P Δ T (sort s) → False)

theorem ofCall (r : Rules P e) (g : R P Γ (app (lam A b) a) T)
    (n : ¬ Recover P Γ (b.inst a)) : SourceData P e := by
  obtain ⟨_, _, f, y, _⟩ := Pair.appInv g
  obtain ⟨_, _, t, x, p⟩ := Repair.generation f
  obtain ⟨_, _, eq, d, _⟩ := t.pi_inv
  cases eq
  obtain ⟨_, _, l, v, _⟩ := Pair.form p
  exact elevate r l (storeSort r x v) y d (storeLoss (valid y) n)

theorem ofInterior (r : Rules P e) {lo : Nat} (h : InteriorSupply.Test P e lo) :
    SourceData P e := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, u, _⟩ := h
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, x, bad, _⟩, _⟩ := u
  exact ofCall r x bad

theorem dataBlock (r : Rules P e) (h : SourceData P e) :
    Block P (input e) (lhs e) (rhs e) := by
  obtain ⟨_, _, _, _, l, d, x, _, no⟩ := h
  exact blockedGuard r l d x no

theorem blocks (r : Rules P e) (h : SourceData P e) : Edge P (mark e) (mark e) :=
  repeatEdge r (dataBlock r h)

theorem noEP (w : Edge P (mark e) (mark e)) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, u, _⟩ := w
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, f⟩ := u
  exact (ResidualCall.redex P).mpr ⟨_, f⟩

theorem universal :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔
      Edge NormalTelescope.system (mark none) (mark none) := by
  have r := NormalTelescope.rules
  exact ⟨fun h => blocks r (ofInterior r ((InteriorSupply.universalTest 0).mp h)),
    fun w h => noEP w (NormalTelescope.systemEP h)⟩

theorem star : ¬ EP Delay.P ↔ Edge Delay.P (mark ()) (mark ()) := by
  have r := NormalTelescope.starRules
  exact ⟨fun h => blocks r (ofInterior r ((InteriorSupply.starTest 0).mp h)), noEP⟩

end FrontierResearch.ReturnSite
