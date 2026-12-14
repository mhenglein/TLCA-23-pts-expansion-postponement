import FrontierResearch.PredicateHeadReturn

namespace FrontierResearch.PredicateHead
open Tm Regular
open NormalTelescope (Rules Tel Supply wrap)
open NormalReturn (arr)
open HeadCall (Recover)
open PredicateBinder (delay)
open ClosedReturn (Lost)
open ActualIdentity (ident Crossing hvar useAt)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p t : S} {C X Y T V W E G : Tm S}
  {u a b d g h m r x y z : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

theorem endAt {D : Tm S → Prop} (p : ActualIdentity.Route D i V T) (j : Red V W) :
    Red W T := by
  have h : ∃ k, ActualIdentity.Route D k W T := by
    apply Erasing.iterate (G := fun m => ∃ k, ActualIdentity.Route D k m T) _ j ⟨_, p⟩
    rintro _ _ l ⟨_, g⟩
    obtain ⟨_, _, b⟩ := g.after l
    exact ⟨_, b⟩
  obtain ⟨_, g⟩ := h
  exact g.red

theorem atDelay (r : Rules P e) (h : Crossing P e Y C X V) (j : Red V W) :
    R P [] (delay W (ident Y)) W ∧ Red W (arr Y Y) := by
  obtain ⟨_, k⟩ := h.rest
  have u := endAt k j
  exact ⟨FixedPredicate.delayId r (k.all j) (ActualIdentity.identity r h.domain)
    (Conv.red u).symm, u⟩

theorem shifted (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (d : Supply P Z Γ σ) (h : Crossing P e (NormalTelescope.prod Z E)
      (ActualIdentity.body e Z Γ σ E (hvar Γ)) X V)
    (l : ¬ Recover P (Γ ++ [NormalTelescope.prod Z E, V])
      (wrap e (useAt Z Γ σ (hvar Γ)))) (j : Red V W) :
    Lost P [] ((ActualIdentity.body e Z Γ σ E (hvar Γ)).inst
      (delay W (ident (NormalTelescope.prod Z E)))) := by
  obtain ⟨_, k⟩ := h.rest
  obtain ⟨y, p⟩ := atDelay r h j
  rw [ActualIdentity.plug r z x d y]
  apply SingleChange.lost
  intro t
  have a := ActualIdentity.reopen r z x d Tel.nil.valid t
  exact l ⟨_, .refl, replace r d h.domain h.normal k.first j p a⟩

theorem start (r : Rules P e) (h : Crossing P e Y C X V) :
    R P [] (C.inst (delay X (ident Y))) (sort e) := by
  obtain ⟨_, k⟩ := h.rest
  exact instantiate h.body (FixedPredicate.delayId r h.first (ActualIdentity.identity r h.domain)
    (Conv.red (h.step.one.red.trans k.red)).symm)

end FrontierResearch.PredicateHead
