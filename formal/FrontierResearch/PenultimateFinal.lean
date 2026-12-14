import FrontierResearch.PenultimateStep

namespace FrontierResearch.Penultimate
open Tm Regular
open NormalTelescope (Tel seven Blocks)
open FreshApplied (Fresh)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e t : S} {V W I : Tm S}
  {u v d h n w x z : Tm S} {σ τ : Nat → Tm S} {k l lo : Nat}

theorem seed (h : ¬ NormalTelescope.Seven P e lo) :
    ∃ Z Γ σ, lo < Γ.length ∧ Seed P e Z Γ σ := by
  apply Classical.byContradiction
  intro k
  apply h
  intro Z Γ σ W V z d l x
  exact Classical.byContradiction fun n =>
    k ⟨_, _, _, l, z, d, by simp, x, NormalTelescope.sevenFixed d, n⟩

theorem Seed.notEP (h : Seed P e Z Γ σ) : ¬ EP P := by
  have k := transport (Subject.sound h.sorted) (h.blocks.supply.ordinary h.tel)
  rw [h.same] at k
  intro ep
  exact h.lost ⟨_, Repair.exactSort (Repair.drop (ep _ _ _ k))⟩

def Test (P : Spec S) (e : S) (lo : Nat) :=
  ∃ Z Γ σ τ, lo < Γ.length ∧ Seed P e Z Γ σ ∧ Lifted P e Z Γ σ τ

theorem force (w : Fresh P e) (h : ¬ NormalTelescope.Seven P e lo) : Test P e lo := by
  obtain ⟨_, _, _, l, v⟩ := seed h
  obtain ⟨_, t⟩ := raise w v
  exact ⟨_, _, _, _, l, v, t⟩

theorem Test.notEP (u : Test P e lo) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ := u
  exact h.notEP

theorem universal (lo : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Test NormalTelescope.system none lo :=
  ⟨fun h => force FreshApplied.omega (fun t => h ((NormalTelescope.universalSeven lo).mpr t)),
    fun u h => u.notEP (NormalTelescope.systemEP h)⟩

theorem star (lo : Nat) : ¬ EP Delay.P ↔ Test Delay.P () lo :=
  ⟨fun h => force FreshApplied.star (fun t => h ((NormalTelescope.singleSeven lo).mpr t)),
    Test.notEP⟩

def Return (P : Spec S) (e : S) (lo : Nat) :=
  ∃ Z Γ σ, lo < Γ.length ∧ Tel P Z ∧ Blocks P Z Γ σ ∧ R P Z (seven e) (sort e) ∧
    Unique P Γ (right Z σ e) e

theorem Test.returned (h : Test P e lo) : Return P e lo := by
  obtain ⟨_, _, _, _, l, u, _, _, _, _, k, _⟩ := h
  exact ⟨_, _, _, l, u.tel, u.blocks, u.sorted, k⟩

theorem Return.notEP (h : Return P e lo) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, _, _, v⟩ := h
  exact v.notEP

theorem universalReturn (lo : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Return NormalTelescope.system none lo :=
  ⟨fun h => ((universal lo).mp h).returned, fun k h => k.notEP (NormalTelescope.systemEP h)⟩

theorem starReturn (lo : Nat) : ¬ EP Delay.P ↔ Return Delay.P () lo :=
  ⟨fun h => ((star lo).mp h).returned, Return.notEP⟩

end FrontierResearch.Penultimate
