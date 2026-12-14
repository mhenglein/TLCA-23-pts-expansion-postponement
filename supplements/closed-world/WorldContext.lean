import FrontierResearch.UpperCallFinal
import FrontierResearch.ClosedReturnIdentity
import FrontierResearch.ActualIdentityPlug

namespace FrontierResearch.ClosedWorld
open Tm Regular Root
open Spines (Spine feed convRen renId changeH expandH feedRed Stuck neutralStep)
open Alternating (Node Pool Incl usePool)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open UpperCall (Moves)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M J : Pool S}
  {Γ Δ Ξ Z : List (Tm S)} {ρ τ : Nat → Nat} {j : Nat}
  {X Y A B T U f d k i m n b : Tm S} {xs : List (Tm S)}

theorem refl (Γ : List (Tm S)) : Moves Γ Γ := by
  induction Γ with
  | nil => exact .nil
  | cons _ _ ih => exact .cons .refl ih

theorem trans (p : Moves Γ Δ) (q : Moves Δ Ξ) : Moves Γ Ξ := by
  induction p generalizing Ξ with
  | nil => exact q
  | cons r _ ih =>
    cases q with
    | cons k l => exact .cons (r.trans k) (ih l)

theorem length (p : Moves Γ Δ) : Γ.length = Δ.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

theorem narrow (p : Moves Γ Δ) (v : Valid P .only Δ) : Application.Narrow P Γ Δ := by
  induction p with
  | nil => exact .same
  | cons r _ ih =>
    obtain ⟨_, y⟩ := ProductHead.previous (v.vars .zero)
    exact .cons (ih (valid y)) r y

/-- Bring a recovered R judgment back to the unreduced declarations. -/
theorem back (p : Moves Γ Δ) (v : Valid P .only Γ) (d : R P Δ m T) : R P Γ m T := by
  have g : MapTo P .only Δ Γ var := by
    refine ⟨v, ?_⟩
    intro j A l
    rw [sub_id]
    clear d
    induction p generalizing j A with
    | nil => cases l
    | cons r _ ih =>
      obtain ⟨_, y⟩ := ProductHead.previous (v.vars .zero)
      cases l with
      | zero => exact .reduce rfl (.start y) (r.ren _)
      | succ k => exact .wk (ih (valid y) k) y
  simpa only [sub_id] using transport d g

/-- The choice of sorts at a later valid context is unrestricted. -/
structure World (P : Spec S) (Γ : List (Tm S)) : Prop where
  valid : Valid P .only Γ
  later : ∀ ⦃Δ⦄, Moves Γ Δ → ∃ Ξ, Moves Δ Ξ ∧ Valid P .only Ξ

theorem empty (P : Spec S) : World P [] := by
  have v : Valid P .only [] := ⟨fun h => .ax h, fun h => by cases h⟩
  refine ⟨v, ?_⟩
  intro Δ q
  cases q
  exact ⟨_, .nil, v⟩

theorem World.down (v : World P Γ) (p : Moves Γ Δ) (u : Valid P .only Δ) : World P Δ :=
  ⟨u, fun _ q => v.later (trans p q)⟩

theorem World.repair (v : World P Γ) (p : Moves Γ Δ) : ∃ Ξ, Moves Δ Ξ ∧ World P Ξ := by
  obtain ⟨_, q, u⟩ := v.later p
  exact ⟨_, q, v.down (trans p q) u⟩

/-- Allow reduction of declarations. Only ordinary typing must transport
    in this direction. R typing transports in the opposite direction. -/
structure Map (P : Spec S) (Γ Δ : List (Tm S)) (ρ : Nat → Nat) : Prop where
  world : World P Δ
  ordinary : ∀ {m T}, D P Γ m T → D P Δ (m.ren ρ) (T.ren ρ)
  vars : ∀ {j T}, Lookup Γ j T → ∃ U, Lookup Δ (ρ j) U ∧ Red (T.ren ρ) U

theorem shrink (p : Moves Γ Δ) (v : World P Δ) : Map P Γ Δ id := by
  have w := narrow p v.valid
  refine ⟨v, ?_, ?_⟩
  · intro m T d
    rw [renId, renId]
    exact Subject.narrow w d
  · intro j T l
    rw [renId]
    exact w.lookup l

theorem Map.self (v : World P Γ) : Map P Γ Γ id := shrink (refl Γ) v

theorem Map.thenMap (w : Map P Γ Δ ρ) (z : Map P Δ Ξ τ) :
    Map P Γ Ξ (fun i => τ (ρ i)) := by
  refine ⟨z.world, fun h => by simpa only [ren_ren] using z.ordinary (w.ordinary h), ?_⟩
  intro j T l
  obtain ⟨_, k, x⟩ := w.vars l
  obtain ⟨_, u, y⟩ := z.vars k
  exact ⟨_, u, by simpa only [ren_ren] using (x.ren τ).trans y⟩

theorem weaken (v : World P (X :: Γ)) : Map P Γ (X :: Γ) Nat.succ := by
  obtain ⟨_, x⟩ := ProductHead.previous (v.valid.vars .zero)
  exact ⟨v, fun h => .wk h (Subject.sound x), fun l => ⟨_, .succ l, .refl⟩⟩

end FrontierResearch.ClosedWorld
