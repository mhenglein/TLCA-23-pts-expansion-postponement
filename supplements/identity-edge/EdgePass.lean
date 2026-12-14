import EdgeBasic

namespace FrontierResearch.IdentityEdge
open Tm Regular Root Spines Alternating Pivotal
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M : Pool S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {X Y A B T U f d k i m : Tm S} {xs : List (Tm S)}

/-- A pool passes its own tests here if every entry already accepts
    every allowed list in the context of that entry. -/
def Local (P : Spec S) (M : Pool S) :=
  ∀ ⦃Δ a A⦄, Valid P .only Δ → usePool M Δ a A → Test P (usePool M) Δ a A

theorem consume (r : Rules P e) (v : Valid P .only Γ) (ok : Local P M)
    (x : Handles P Γ X (sort e)) :
    Test P (usePool M) Γ (lam X (var 0)) (pi X (X.ren Nat.succ)) := by
  intro args T path
  cases path with
  | nil c => exact changeH (monomorphic r x) c
  | @cons _ a A B _ rest _ c _ _ entry tail =>
    obtain ⟨l, p⟩ := Uniqueness.piParts c
    have j := convSub p (Tm.single a)
    rw [← inst, inst_ren_succ] at j
    intro W path
    exact expandH (ok v entry (tail.change (l.symm.trans j))) (feedRed (show Red (app (lam X (var 0)) a) a from .beta) rest) path

/-- The one-argument case needs cofinal sorting of the type argument.
    From two arguments onwards the second entry itself handles the suffix. -/
theorem passes (r : Rules P e) (v : Valid P .only Γ) (ok : Local P M) :
    F P M (point Γ e) := by
  obtain ⟨_, ni, ht, it⟩ := ClosedReturn.fixed r
  refine ⟨Subject.sound (anywhere it v), ⟨e, Subject.sound (anywhere ht v)⟩, ?_⟩
  intro Δ ρ w args U path
  change Spine P _ Δ (H e) args U at path
  change Handles P Δ (feed (identity e) args) U
  cases path with
  | nil c => exact changeH (stableNF ni (anywhere it w.valid)) c
  | @cons _ a A B _ rest _ c _ _ entry tail =>
    obtain ⟨l, p⟩ := Uniqueness.piParts (A := sort e) (B := pi (var 0) (var 1)) c
    have j : Conv (pi a (a.ren Nat.succ)) (B.inst a) := convSub p (Tm.single a)
    have x : Handles P Δ a (sort e) := changeH (ok w.valid entry).empty l.symm
    intro W path
    exact expandH (consume r w.valid ok x (tail.change j)) (feedRed (show Red (app (identity e) a) (lam a (var 0)) from .beta) rest) path

/-- If every extra entry has type H → e, it can take at most one
    argument and this argument has to be from the lower class. -/
theorem narrow (p : Spine P (usePool M) Γ (K e) xs T)
    (h : ∀ ⦃x⦄, M x → low P x ∨ x.type = K e) :
    Spine P (Lower P) Γ (K e) xs T := by
  cases p with
  | nil c => exact .nil c
  | @cons _ a A B _ rest _ c q u entry tail =>
    obtain ⟨l, j⟩ := Uniqueness.piParts (A := H e) (B := sort e) c
    have first : Lower P Γ a A := by
      rcases h entry with y | y
      · exact y
      · change A = K e at y
        exact (apart (y ▸ l)).elim
    refine .cons c q u first ?_
    have z : Conv (sort e) (B.inst a) := convSub j (Tm.single a)
    cases tail with
    | nil b => exact .nil b
    | cons b => exact (disjoint (z.trans b)).elim

theorem accept (h : Incl M (high P)) (q : ∀ ⦃x⦄, M x → low P x ∨ x.type = K e) :
    Local P M := by
  intro Δ a A v entry xs T path
  rcases q entry with d | d
  · exact (openLow P d).2.2.here v (path.mono fun k => h k)
  · change A = K e at d
    subst A
    exact (h entry).2.2.here v (narrow path q)

end FrontierResearch.IdentityEdge
