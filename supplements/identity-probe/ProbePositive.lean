import ProbeShape
import FrontierResearch.PredicateHeadFree

namespace FrontierResearch.IdentityProbe
open Tm Regular Root Spines Alternating IdentityEdge
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H body)
open ContextStep (sh)
open PredicateUse (count uses)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {Γ Δ : List (Tm S)}
  {X Y A B T U f d k i m n a b c g h : Tm S}

/-- If there is no occurrence to substitute, even the empty-list
    response of the upper abstraction already suffices. -/
theorem zero (r : Rules P e) (v : Valid P .only Γ)
    (u : Upper P Γ (lam (H e) b) (K e)) (z : count 0 b = 0) :
    Handles P Γ (app (lam (H e) b) (identity e)) (sort e) := by
  intro Y d
  refine expandH ?_ .beta d
  rw [PredicateUse.drop z]
  intro V p
  obtain ⟨w, j, rfl⟩ := UpperCall.pull p
  obtain ⟨_, _, l, a, f⟩ := (u.2.2.here v).empty (.lam .refl j)
  have ht := ClosedReturn.fixed r
  have nf : NF (K e) := .pi ht.1 .sort
  cases nf.frozen a
  obtain ⟨_, _, rfl, x, y⟩ := fromLam l
  cases ht.1.frozen x
  obtain ⟨_, _, i, g, _⟩ := Repair.generation f
  obtain ⟨_, _, eq, _, q⟩ := i.pi_inv
  cases eq
  have a' : R P (H e :: Γ) _ (sort e) := .reduce rfl g q
  have w' := instantiate a' (anywhere ht.2.2.2 v)
  have stable := PredicateHead.preserve (j.trans y) z
  rw [PredicateUse.drop stable] at w'
  exact ⟨_, _, y.ren Nat.pred, .refl, w'⟩

theorem positive (r : Rules P e) (h : Bad P Γ e (lam (H e) b)) :
    0 < count 0 b :=
  Nat.pos_of_ne_zero (fun z => h.2.2 (zero r h.1 h.2.1 z))

end FrontierResearch.IdentityProbe
