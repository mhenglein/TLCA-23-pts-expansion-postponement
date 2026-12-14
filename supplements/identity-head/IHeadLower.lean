import IHeadGeneric

namespace FrontierResearch.IdentityHead
open Tm Regular Root Uniqueness
open Spines (Spine feed renId changeH)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open ClosedWorld (K World Lower Upper)
open TwinStream (Head)
open WeakHead (Step)
universe u
variable {S : Type u} {P : Spec S} {e s : S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {σ : Nat → Tm S} {j : Nat}
  {X Y A B T U f d k i m n b a : Tm S} {xs : List (Tm S)}

open ClosedWorld (Accepts acceptsOfEP Alive)
open NormalTelescope (system)

theorem closedRen {o} (d : Has P o [] m T) (ρ : Nat → Nat) : m.ren ρ = m := by
  rw [ren_as_sub]
  exact (NormalTelescope.scope d _ var (by intro i h; cases h)).trans (sub_id m)

theorem strengthen (d : D P [] m (sort e)) (a : R P Γ m (sort e)) :
    R P [] m (sort e) := by
  induction Γ with
  | nil => exact a
  | cons X Γ ih =>
    obtain ⟨_, x⟩ := ProductHead.previous a
    have h := Thin.drop (m := m) (valid x) a (by rw [closedRen d]; exact .refl)
    rw [closedRen d] at h
    exact ih h

theorem closedResponse (d : D P [] m (sort e)) (h : Handles P Γ m (sort e)) :
    Handles P [] m (sort e) := by
  intro V p
  obtain ⟨_, _, q, t, y⟩ := h p
  cases t.fromSort
  exact ⟨_, _, q, .refl, strengthen (Subject.reduction d (p.trans q)) y⟩

theorem test (r : Rules P e) (v : World P Γ) (l : Lower P Γ i (H e))
    (h : Returns i) (u : Upper P [] k (K e)) :
    Handles P [] (app k (identity e)) (sort e) := by
  have x := ClosedWorld.left (ClosedWorld.empty P) v
  have t := ClosedWorld.upperMove u x
  rw [renId, renId] at t
  have y := ClosedWorld.upperMove (ClosedWorld.upperI r) x
  change Upper P Γ ((identity e).ren id) ((H e).ren id) at y
  rw [renId, renId] at y
  have p := ClosedWorld.upperMove (ClosedWorld.included P (ClosedWorld.smallK r)) x
  rw [renId, renId] at p
  have q : Handles P Γ (app (app (app i (K e)) k) (identity e)) (sort e) :=
    ClosedWorld.three r v p t rfl y l
  apply closedResponse (.app (B := sort e) u.typed (Subject.sound (ClosedReturn.fixed r).2.2.2))
  intro V z
  exact q ((Red.app (h.apply (K e) k).red .refl).trans z)

theorem enough (r : Rules P e) (v : World P Γ) (l : Lower P Γ i (H e))
    (h : Returns i) : EP P := by
  apply (ClosedWorld.criterion r).mpr
  intro k u
  exact ClosedWorld.aliveOfHandles (test r v l h u)

def Product (P : Spec S) (e : S) :=
  ∃ Γ i X a A B, World P Γ ∧ Lower P Γ i (H e) ∧ Red (app (app i X) a) (pi A B)

theorem product (r : Rules P e) : EP P ↔ Product P e := by
  constructor
  · intro ep
    exact ⟨[], identity e, sort e, H e, sort e, pi (var 0) (var 1), ClosedWorld.empty P,
      ClosedWorld.collapse ep (ClosedWorld.upperI r), .trans (.app .beta .refl) .beta⟩
  · rintro ⟨_, _, _, _, _, _, v, l, z⟩
    exact enough r v l (ofProduct r (ClosedWorld.openLow P l).typed z)

theorem universal : (∀ (I : Type u) (Q : Spec I), EP Q) ↔ Product system none :=
  ClosedWorld.globalEP.trans (product NormalTelescope.rules)

theorem single : EP Delay.P ↔ Product Delay.P () :=
  product NormalTelescope.starRules

end FrontierResearch.IdentityHead
