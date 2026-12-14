import WorldGraph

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

open HeadCall (Recover)

theorem Alive.up (g : Alive P Γ n) (r : Red m n) : Alive P Γ m := by
  intro V q
  obtain ⟨_, x, z⟩ := ((Conv.red q).symm.trans (.red r)).join
  obtain ⟨_, p, y⟩ := g z
  exact ⟨_, x.trans p, y⟩

theorem Entry.down (a : Entry P M Γ m T) (p : Red m n) : Entry P M Γ n T := by
  refine ⟨Subject.reduction a.typed p, a.sorted, a.good, ?_⟩
  intro Δ ρ w xs U path y
  exact GapTerm.stable (a.safe w path y) (feedRed (p.ren ρ) xs)

theorem Bad.down (a : Bad P e k) (p : Red k m) : Bad P e m :=
  ⟨Entry.down a.1 p, fun ok => a.2 (ok.up (.app p .refl))⟩

theorem exposeBad (r : Rules P e) (a : Bad P e k) : ∃ A b, Red k (lam A b) := by
  apply Classical.byContradiction
  intro no
  have y : Handles P [] k (K e) := (a.1.safe.here (empty P)).empty (.inl a.1.good)
  have x : Handles P [] (identity e) (H e) := stableNF (ClosedReturn.fixed r).2.1 (ClosedReturn.fixed r).2.2.2
  have u : Stuck k := fun h => no ⟨_, _, h⟩
  exact a.2 (aliveOfHandles (neutralStep (B := sort e) u y x).2)

/-- All lower substitutions work, including those in open worlds.
    Substituting the closed identity leads to a permanent loss. -/
structure Witness (P : Spec S) (e : S) (b : Tm S) : Prop where
  exact : R P [H e] b (sort e)
  lower : ∀ ⦃Δ i⦄, World P Δ → Lower P Δ i (H e) →
    Handles P Δ (b.inst i) (sort e)
  loss : ∃ n, Red (b.inst (identity e)) n ∧ ¬ Recover P [] n

theorem fromBad (r : Rules P e) (a : Bad P e k) :
    ∃ b, Red k (lam (H e) b) ∧ Witness P e b := by
  obtain ⟨_, _, rf⟩ := exposeBad r a
  have v := empty P
  obtain ⟨nf, _, _, it⟩ := ClosedReturn.fixed r
  obtain ⟨_, b, _, _, _, l, w, t, c, q, y, _, _⟩ :=
    Functions.matchBinder (A := H e) (B := sort e) ((a.1.safe.here v).empty (.inl a.1.good))
      rf it .refl
  cases nf.frozen w
  cases c.fromSort
  have reach : Red k (lam (H e) b) := rf.trans (.lam l t)
  refine ⟨b, reach, .reduce rfl y q, ?_, ?_⟩
  · intro Δ i u x W d
    have h := a.1.safe (left v u)
    rw [renId, renId] at h
    have path : Spine P (Lower P) Δ (K e) [i] (sort e) :=
      .cons (.red .refl) (Subject.sound (atK r u.valid)) (openLow P x).typed x (.nil (.red .refl))
    exact h path (endSort P _ e) ((Red.app reach .refl).trans (.trans .beta d))
  · apply Classical.byContradiction
    intro no
    apply a.2
    refine Alive.up ?_ ((Red.app reach .refl).trans .beta)
    exact fun _ p => Classical.byContradiction (fun z => no ⟨_, p, z⟩)

theorem typed (r : Rules P e) (x : Witness P e b) :
    R P [] (lam (H e) b) (K e) ∧
    R P [] (app (lam (H e) b) (identity e)) (sort e) ∧
    R P [] (b.inst (identity e)) (sort e) := by
  have i := (ClosedReturn.fixed r).2.2.2
  have d : R P [] (lam (H e) b) (K e) := .abs x.exact (atK r (empty P).valid)
  exact ⟨d, .app (B := sort e) d i, instantiate x.exact i⟩

theorem Witness.bad (r : Rules P e) (x : Witness P e b) : Bad P e (lam (H e) b) := by
  refine ⟨bindUpper r (Subject.sound (ClosedReturn.fixed r).2.2.1)
    (Subject.sound x.exact) (goodH r) ?_, ?_⟩
  · intro Δ ρ i w l
    have eq : b.ren (under ρ) = b := by
      rw [ren_as_sub]
      refine (NormalTelescope.scope x.exact _ var ?_).trans (sub_id b)
      intro j h
      cases j with
      | zero => rfl
      | succ j => cases Nat.lt_of_succ_lt_succ h
    rw [eq]
    intro V p
    exact x.lower w.world l p
  · intro ok
    obtain ⟨_, p, no⟩ := x.loss
    exact no (ok (.trans .beta p))

theorem separation (r : Rules P e) : (¬ EP P) ↔ ∃ b, Witness P e b := by
  rw [failure r]
  constructor
  · rintro ⟨_, a⟩
    obtain ⟨_, _, x⟩ := fromBad r a
    exact ⟨_, x⟩
  · rintro ⟨_, x⟩
    exact ⟨_, x.bad r⟩

theorem persist (r : Rules P e) (a : Bad P e k) (p : Red k m) :
    Bad P e m ∧ ∃ b, Red m (lam (H e) b) ∧ Witness P e b :=
  ⟨a.down p, fromBad r (a.down p)⟩

end FrontierResearch.ClosedWorld
