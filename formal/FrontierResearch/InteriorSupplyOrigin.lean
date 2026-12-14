import FrontierResearch.InteriorSupplyRetained

namespace FrontierResearch.InteriorSupply
open Tm Regular
open NormalTelescope (Rules Tel prod feed closeProd tail abs skip)
open ResidualCall (Source From)
open ActualIdentity (applyLast)
open DomainDescent (slot Original Head)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e t : S} {A T E : Tm S}
  {u g m n r w x y z : Tm S} {σ : Nat → Tm S} {i k : Nat} {H : Source S}

theorem slotMap (w : MapTo P .ordinary (Δ ++ A :: Ξ) Γ σ) (E : Tm S) :
    From P (slot Ξ A (abs Δ E)) Γ (ann Δ σ A) (inner Δ σ E) (σ Δ.length) := by
  refine ⟨_, earlierMap w, ?_, ?_, ?_⟩
  · change Red ((A.ren Nat.succ).sub (skip Δ σ)) _
    rw [sub_ren]
    exact .refl
  · change Red (((abs Δ E).ren (under Nat.succ)).sub (lift (skip Δ σ))) _
    rw [sub_ren]
    have k : (fun i => lift (skip Δ σ) (under Nat.succ i)) = lift (tail (skip Δ σ)) := by
      funext i; cases i <;> rfl
    rw [k]
    exact .refl
  · change Red (skip Δ σ 0) _
    simp only [skip, Nat.zero_add]
    exact .refl

theorem introduced (r : Rules P e) (z : Tel P (Δ ++ A :: Ξ))
    (x : R P (Δ ++ A :: Ξ) E (sort e)) :
    Original P e (Δ ++ A :: Ξ) E (slot Ξ A (abs Δ E)) := by
  obtain ⟨_, _, w⟩ := DomainDescent.earlier z
  have t := abstracted (Δ := Δ ++ [A]) (Ξ := Ξ) r
    (by simpa using z) (m := E) (by simpa using x) (T := sort e)
    (by simpa using z.valid.sorts r.ax)
  rw [DomainDescent.absOuter, DomainDescent.prodOuter] at t
  exact ⟨_, _, _, rfl, rfl, applyLast w t⟩

theorem feedHead (u : Head P H Γ m n) (Δ : List (Tm S)) (σ : Nat → Tm S) :
    Head P H Γ (feed Δ σ m) (feed Δ σ n) := by
  induction Δ generalizing σ with
  | nil => exact u
  | cons _ _ i => exact .left (i _)

theorem packHead (u : Head P H Z m n) :
    Head P H [] (prod Z m) (prod Z n) := by
  induction Z generalizing m n with
  | nil => exact u
  | cons _ _ i => exact i (.right u)

theorem sideHead (u : Head P H Z m n) (r : Rules P e)
    (z : Tel P Z) (x : R P Z E (sort e)) (y : R P Z m (sort e)) :
    Head P H [] (side Z E m) (side Z E n) := by
  refine .right ?_
  rw [ren_as_sub, ren_as_sub]
  apply (packHead u).sub (Subject.sound (closeProd r z y))
  have t := Subject.sound (closeProd r z x)
  exact ⟨(valid t).extend t, fun g => by cases g⟩

end FrontierResearch.InteriorSupply
