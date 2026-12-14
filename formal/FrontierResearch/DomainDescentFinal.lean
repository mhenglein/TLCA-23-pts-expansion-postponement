import FrontierResearch.DomainDescentSplit

namespace FrontierResearch.DomainDescent
open Tm Regular
open NormalTelescope (Tel prod seven)
open NormalReturn (arr)
open HeadCall (CanType)
open ExtraArgument.Fixed (NF)
open FreshApplied (Fresh)
open ActualIdentity (ident Crossing old)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e t : S} {A C X Y T V W I : Tm S}
  {u v d g h n w x y z : Tm S} {σ : Nat → Tm S} {j k l lo : Nat}

open NormalTelescope (Blocks system wrap)
open ActualIdentity (useAt hvar body)
open HeadCall (Recover)

def Detail (P : Spec S) (e : S) (lo : Nat) :=
  ∃ Z Γ σ X V, Tel P Z ∧ Blocks P Z Γ σ ∧ lo < Γ.length ∧ 2 ≤ Γ.length ∧
    R P Z (seven e) (sort e) ∧ (seven e).sub σ = seven e ∧
    let Y := prod Z (seven e)
    let A := old Z (seven e)
    let W := wrap e (useAt Z Γ σ (hvar Γ))
    let C := body e Z Γ σ (seven e) (hvar Γ)
    ActualIdentity.Route (fun t => R P [] t (sort e)) Z.length A (arr Y Y) ∧
    Red A X ∧ Crossing P e Y C X V ∧ Located P e Z X V ∧ NF W ∧
    CanType P (Γ ++ [Y, X]) W ∧
    (∀ {T}, Red V T → ¬ Recover P (Γ ++ [Y, T]) W) ∧
    ¬ Recover P (Γ ++ [Y]) (wrap e (useAt Z Γ σ (ident Y)))

theorem detail (w : Fresh P e) :
    ActualIdentity.Exact P e lo ↔ Detail P e lo := by
  constructor
  · rintro ⟨_, _, _, _, _, z, d, l, j, x, u, t, k, v, n, g⟩
    exact ⟨_, _, _, _, _, z, d, l, j, x, u, t, k, v, locateCrossing w z x k v, n, g⟩
  · rintro ⟨_, _, _, _, _, z, d, l, j, x, u, t, k, v, _, n, g⟩
    exact ⟨_, _, _, _, _, z, d, l, j, x, u, t, k, v, n, g⟩

theorem universal (lo : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Detail system none lo :=
  (ActualIdentity.exactUniversal lo).trans (detail FreshApplied.omega)

theorem star (lo : Nat) : ¬ EP Delay.P ↔ Detail Delay.P () lo :=
  (ActualIdentity.exactSingle lo).trans (detail FreshApplied.star)

def Test (P : Spec S) (e : S) :=
  ∃ Z H, Tel P Z ∧ R P Z (seven e) (sort e) ∧ Split P e Z H

theorem Detail.test (d : Detail P e lo) : Test P e := by
  obtain ⟨_, _, _, _, _, z, _, _, _, x, _, _, _, _, ⟨_, _, _, _, _, k⟩, _⟩ := d
  exact ⟨_, _, z, x, k⟩

theorem Test.notEP (t : Test P e) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, u, k, _⟩ := t
  intro ep
  obtain ⟨_, _, y⟩ := Repair.drop (ep _ _ _ (Subject.reduction (Subject.sound u) .beta))
  exact k ⟨_, y⟩

theorem universalTest :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Test system none :=
  ⟨fun h => ((universal 0).mp h).test, fun k h => k.notEP (NormalTelescope.systemEP h)⟩

theorem starTest : ¬ EP Delay.P ↔ Test Delay.P () :=
  ⟨fun h => ((star 0).mp h).test, Test.notEP⟩

end FrontierResearch.DomainDescent
