import FrontierResearch.PenultimateStage

namespace FrontierResearch.Penultimate
open Tm Regular
open NormalTelescope (Rules Tel Supply prod closeProd)
open NormalReturn (arr)
open ExtraArgument.Fixed (NF)
open SingleChange (SomeSort)
open ActualIdentity (ident Crossing Cut body hvar)
open ClosedReturn (Lost)
open InteriorSupply (stage side)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e s t : S} {A X V E : Tm S}
  {u v a b c d f g h n r x y z : Tm S} {σ : Nat → Tm S} {j k l : Nat}

theorem atSide (r : Rules P e) (z : Tel P (Δ ++ Ξ))
    (x : R P (Δ ++ Ξ) E (sort e)) (v : NF E) :
    R P [] (side (Δ ++ Ξ) E (stage Δ var E)) (sort e) :=
  (ActualIdentity.route r z x v).all (sideReach r z x)

theorem keepSide (r : Rules P e) (z : Tel P (Δ ++ Ξ)) (d : Supply P (Δ ++ Ξ) Γ σ)
    (x : R P (Δ ++ Ξ) E (sort e)) (v : NF E) :
    R P [side (Δ ++ Ξ) E (stage Δ var E)] (body e (Δ ++ Ξ) Γ σ E (hvar Γ)) (sort e) ↔
      SomeSort P Γ (stage Δ σ E) := by
  have a := atSide r z x v
  have h := sideReach r z x
  have y := InteriorSupply.boundary r z x v d (reach r z x)
  constructor
  · exact fun t => y.mp ((ActualIdentity.restored r z x d a h).mp ⟨_, _, .refl, t⟩)
  · exact fun t => ActualIdentity.restore r z x d a h (y.mpr t)

theorem loseSide (r : Rules P e) (z : Tel P (Δ ++ Ξ)) (d : Supply P (Δ ++ Ξ) Γ σ)
    (x : R P (Δ ++ Ξ) E (sort e)) (v : NF E) (h : Lost P Γ (stage Δ σ E)) :
    Lost P [side (Δ ++ Ξ) E (stage Δ var E)] (body e (Δ ++ Ξ) Γ σ E (hvar Γ)) := by
  intro _ t _ y
  have g := (ActualIdentity.restored r z x d (atSide r z x v) (sideReach r z x)).mp
    ⟨_, _, t, y⟩
  obtain ⟨_, _, k, u⟩ := (InteriorSupply.boundary r z x v d (reach r z x)).mp g
  exact h k _ u

theorem cross (r : Rules P e) (z : Tel P Z) (d : Supply P Z Γ σ)
    (x : R P Z E (sort e)) (v : NF E) (lost : Lost P Γ (E.sub σ))
    (f : R P [] X (sort e)) (s : R P [] V (sort e)) (u : Cut X V)
    (t : Cut V (arr (prod Z E) (prod Z E)))
    (c : R P [X] (body e Z Γ σ E (hvar Γ)) (sort e))
    (l : Lost P [V] (body e Z Γ σ E (hvar Γ))) :
    Crossing P e (prod Z E) (body e Z Γ σ E (hvar Γ)) X V := by
  have n := z.normalProd v
  have y := closeProd r z x
  have j : Lost P [] (pi V (body e Z Γ σ E (hvar Γ))) := ActualIdentity.loseProduct s l
  have a := ActualIdentity.reapply r f c (u.one.red.trans t.one.red) (ActualIdentity.identity r y)
  have b : Lost P [] ((body e Z Γ σ E (hvar Γ)).inst (ident (prod Z E))) :=
    ActualIdentity.actual r z x v d lost
  exact ⟨n, y, f, u, ⟨1, .step s t (.done (SingleChange.arrow r y y) (.pi n (n.ren _)))⟩,
    c, .prod f c (r.rule _), l, j,
    SingleChange.lostRed j (Par.pi u.parallel (.id _)).triangle.red,
    a, b, SingleChange.lostRed b
      (Par.beta (A := X) (.id _) (.id (ident (prod Z E)))).triangle.red⟩

end FrontierResearch.Penultimate
