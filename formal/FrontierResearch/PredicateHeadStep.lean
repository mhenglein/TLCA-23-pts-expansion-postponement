import FrontierResearch.PredicateHeadArms
import FrontierResearch.NormalPair

namespace FrontierResearch.PredicateHead
open Tm Regular
open NormalTelescope (Rules prod)
open NormalReturn (arr)
open ExtraArgument.Fixed (NF)
open PredicateBinder (delay)
open Erasing (One)
open ActualIdentity (ident Crossing)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e t : S} {C X Y V W E F : Tm S}
  {u v a b d f g h m r y : Tm S} {σ : Nat → Tm S} {j k l : Nat}

theorem atFeed (k : One f g) (Z : List (Tm S)) (σ : Nat → Tm S) :
    One (NormalTelescope.feed Z σ f) (NormalTelescope.feed Z σ g) := by
  induction Z generalizing σ with
  | nil => exact k
  | cons _ _ j => exact .funPos (j _)

theorem atProd (k : One f g) (Z : List (Tm S)) :
    One (prod Z f) (prod Z g) := by
  induction Z generalizing f g with
  | nil => exact k
  | cons _ _ j => exact j (.cod k)

theorem once (k : One f g) (Z Γ : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) (e : S) :
    One (ActualIdentity.body e Z Γ σ E f) (ActualIdentity.body e Z Γ σ E g) :=
  .cod (atProd (.cod (.arg (NormalPair.rename (.body (NormalPair.rename
    (atFeed (.funPos k) Z σ) _)) _))) Γ)

theorem sameType (r : Rules P e) (h : Crossing P e Y C X V) (j : Red X W) :
    R P [] (ident W) (arr (arr Y Y) (arr Y Y)) ∧
    R P [] (delay W (ident Y)) (arr Y Y) := by
  obtain ⟨_, k⟩ := h.rest
  have g := ActualIdentity.Route.step (F := fun a => R P [] a (sort e)) h.first h.step k
  have u := endAt g j
  have b : R P [] (ident W) (arr (arr Y Y) (arr Y Y)) :=
    .reduce rfl (ActualIdentity.identity r (g.all j)) (.pi u (u.ren _))
  have d := Has.app b (ActualIdentity.identity r h.domain)
  rw [inst_ren_succ] at d
  exact ⟨b, d⟩

theorem everywhere (r : Rules P e) (h : Crossing P e Y C X V)
    (d : Red (delay X (ident Y)) m) : R P [] m (arr Y Y) := by
  obtain ⟨_, _, v, t, k⟩ := Root.fromApp d
  cases (NF.lam h.normal NF.var).frozen t
  obtain ⟨_, _, rfl, l, g⟩ := Root.fromLam v
  cases NF.var.frozen g
  rcases k with rfl | ⟨_, _, eq, y⟩
  · exact (sameType r h l).2
  cases eq
  cases (NF.lam h.normal NF.var).frozen y
  exact ActualIdentity.identity r h.domain

end FrontierResearch.PredicateHead
