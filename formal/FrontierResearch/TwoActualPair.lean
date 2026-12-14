import FrontierResearch.TwoActualSpine

namespace FrontierResearch.TwoActual
open Tm Regular
open NormalTelescope (Tel Supply prod closed closedRen)
open NormalReturn (arr)
open ClosedReturn (identity)
open ActualIdentity (ident)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e : S} {A T E g b d m n : Tm S}
  {σ τ : Nat → Tm S} {i j k l : Nat}

theorem Input.passRed (_v : Input P e Z E σ) :
    Red (pass e Z E (identity e)) (NormalTelescope.abs Z E) :=
  .trans (.app .beta .refl) .beta

theorem through (Z : List (Tm S)) (τ : Nat → Tm S) (d : R P [] m T) (h : τ 0 = m) :
    NormalTelescope.lifted Z τ Z.length = m := by
  induction Z with
  | nil => exact h
  | cons _ _ j => rw [List.length_cons, NormalTelescope.lifted, lift, j, closedRen d]

theorem Input.bridgeRed (v : Input P e Z E σ) (h : τ 0 = identity e) :
    Red ((bridge e Z E).sub τ) (prod Z E) := by
  have b := (ClosedReturn.fixed v.rules).2.2.2
  rw [bridge, ActualIdentity.prodSub v.tel.valid, NormalTelescope.feedSub,
    v.passSub, sub, through Z τ b h]
  have g : ∀ i, i < Z.length → (var i).sub (NormalTelescope.lifted Z τ) = var i :=
    fun _ k => ActualIdentity.keep _ _ k
  rw [feedEq g]
  exact (SingleChange.packRed Z (NormalTelescope.feedRed _ _ v.passRed)).trans
    (ActualIdentity.delayRed v.rules v.tel v.typed)

theorem Input.secondRed (v : Input P e Z E σ) (h : τ 0 = identity e) :
    Red ((second e Z E).sub τ) (arr (prod Z E) (prod Z E)) := by
  rw [second, arr, sub, closed v.y, sub_ren_succ]
  exact .pi .refl ((v.bridgeRed h).ren _)

theorem Input.id (v : Input P e Z E σ) :
    R P [] (ident (prod Z E)) (arr (prod Z E) (prod Z E)) :=
  ActualIdentity.identity v.rules v.y

theorem Input.supply (v : Input P e Z E σ) :
    Supply P (TwoActual.pair e Z E) [] (TwoActual.args e (prod Z E)) := by
  refine ⟨Tel.nil.valid, ?_, ?_⟩
  · rintro (_ | _ | n) k
    · exact .lam (v.tel.normalProd v.normal) .var
    · exact (ClosedReturn.fixed v.rules).2.1
    · exact (Nat.not_lt_of_ge (Nat.le_add_left 2 n) k).elim
  · intro i A l
    cases l with
    | zero =>
      rw [sub_ren]
      exact ⟨_, v.id, .symm (.red (v.secondRed rfl))⟩
    | succ l =>
      cases l with
      | zero =>
        rw [sub_ren, sub_ren, closed v.h]
        exact ⟨_, (ClosedReturn.fixed v.rules).2.2.2, .red .refl⟩
      | succ l => cases l

end FrontierResearch.TwoActual
