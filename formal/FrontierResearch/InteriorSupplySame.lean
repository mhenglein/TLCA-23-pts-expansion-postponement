import FrontierResearch.InteriorSupplySurvive

namespace FrontierResearch.InteriorSupply
open Tm Regular
open NormalTelescope (Rules Tel prod abs seven sevenNF)
open ExtraArgument.Fixed (NF)
open FreshApplied (Fresh)
open ActualIdentity (ident Crossing copy)
open VisibleArgument (Obstruction)
open DomainDescent (slot Original Split Head Request Inverted)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t o : S}
  {A C L X V E : Tm S} {u v c h r w x y z : Tm S} {σ : Nat → Tm S} {j k l : Nat}

theorem atHead (r : Rules P e) (z : Tel P (Δ ++ A :: Ξ))
    (x : R P (Δ ++ A :: Ξ) E (sort e)) (v : NF E)
    (j : Red (copy (Δ ++ A :: Ξ) E) (stage (Δ ++ [A]) var E)) :
    Head P (slot Ξ A (abs Δ E)) []
      (side (Δ ++ A :: Ξ) E (stage (Δ ++ [A]) var E))
      (side (Δ ++ A :: Ξ) E (stage Δ var E)) := by
  have p := (ActualIdentity.copied r z x (z.valid.sorts r.ax) v).all j
  apply sideHead _ r z x p
  rw [before, after]
  exact feedHead (.root (slotMap (Δ := Δ) (ResidualCall.reflMap (valid (Subject.sound x))) E)) _ _

def Same (P : Spec S) (e : S) (Δ Ξ : List (Tm S)) (A E X V : Tm S) :=
  let H := slot Ξ A (abs Δ E)
  let Z := Δ ++ A :: Ξ
  Original P e Z E H ∧ Head P H [] X V ∧ Request P H [] X (ident (prod Z E)) ∧
    Inverted P H ∧ Split P e Z H

theorem same (w : Fresh P e) (z : Tel P (Δ ++ A :: Ξ))
    (x : R P (Δ ++ A :: Ξ) (seven e) (sort e))
    (j : Red (copy (Δ ++ A :: Ξ) (seven e)) (stage (Δ ++ [A]) var (seven e)))
    (v : Crossing P e (prod (Δ ++ A :: Ξ) (seven e)) C
      (side (Δ ++ A :: Ξ) (seven e) (stage (Δ ++ [A]) var (seven e)))
      (side (Δ ++ A :: Ξ) (seven e) (stage Δ var (seven e)))) :
    Same P e Δ Ξ A (seven e)
      (side (Δ ++ A :: Ξ) (seven e) (stage (Δ ++ [A]) var (seven e)))
      (side (Δ ++ A :: Ξ) (seven e) (stage Δ var (seven e))) := by
  have o := introduced w.base z x
  have h := atHead w.base z x (sevenNF e) j
  have k := DomainDescent.ask w.base v h
  exact ⟨o, h, k, k.directCall.invert, DomainDescent.split w z o k.directCall⟩

theorem obstruct (h : Survives P Γ Δ σ E A L c) :
    Obstruction P Γ (σ Δ.length) (ann Δ σ A) (inner Δ σ E) := by
  obtain ⟨s, t, _, ⟨_, _, _, p, u, y, l, _, k, _⟩, _⟩ := h
  exact ⟨_, _, _, _, _, s, t, l, y, p, u, k⟩

end FrontierResearch.InteriorSupply
