import WorldCriterion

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

def point (e : S) : Node S := ⟨[], identity e, H e⟩

theorem apart (c : Conv (H e) (K e)) : False :=
  disjoint (Uniqueness.piParts (A := sort e) (B := pi (var 0) (var 1))
    (X := H e) (Y := sort e) c).1

theorem monomorphic (r : Rules P e) (h : Handles P Γ X (sort e)) :
    Handles P Γ (lam X (var 0)) (pi X (X.ren Nat.succ)) := by
  intro W p
  obtain ⟨A, b, rfl, l, j⟩ := fromLam p
  have q : b = var 0 := NF.var.frozen j
  subst b
  obtain ⟨Y, T, t, u, g⟩ := h l
  cases u.fromSort
  exact ⟨_, _, .lam t .refl, .pi (l.trans t) ((l.trans t).ren Nat.succ),
    .abs (.start g) (.prod g (.wk g g) (r.rule _))⟩

theorem smallK (r : Rules P e) : Lower P [] (K e) (sort e) := by
  have v := (empty P).valid
  have h := atK r v
  refine close P ⟨Subject.sound h, ⟨e, Subject.sound (v.sorts r.ax)⟩, sortGood r.ax, ?_⟩
  intro Δ ρ w
  exact atSort (stableNF (.pi (ClosedReturn.fixed r).1 .sort) (anywhere h w.world.valid))

/-- A pool passes its own tests here if every entry already accepts
    every allowed list in the context of that entry. -/
def Local (P : Spec S) (M : Pool S) :=
  ∀ ⦃Δ a A⦄, World P Δ → usePool M Δ a A → Check P M Δ a A

theorem consume (r : Rules P e) (v : World P Γ) (ok : Local P M)
    (x : Handles P Γ X (sort e)) :
    Check P M Γ (lam X (var 0)) (pi X (X.ren Nat.succ)) := by
  intro args T path endT
  cases path with
  | nil c => exact changeH (monomorphic r x) c
  | @cons _ a A B _ rest _ c _ _ entry tail =>
    obtain ⟨l, p⟩ := Uniqueness.piParts c
    have j := convSub p (Tm.single a)
    rw [← inst, inst_ren_succ] at j
    intro W path
    exact expandH (ok v entry (tail.change (l.symm.trans j)) endT) (feedRed (show Red (app (lam X (var 0)) a) a from .beta) rest) path

/-- The one-argument case needs cofinal sorting of the type argument.
    From two arguments onwards the second entry itself handles the suffix. -/
theorem passes (r : Rules P e) (v : World P Γ) (ok : Local P M) :
    F P M ⟨Γ, identity e, H e⟩ := by
  obtain ⟨_, ni, ht, it⟩ := ClosedReturn.fixed r
  refine ⟨Subject.sound (anywhere it v.valid), ⟨e, Subject.sound (anywhere ht v.valid)⟩, goodH r, ?_⟩
  intro Δ ρ w args U path endU
  change Spine P _ Δ (H e) args U at path
  change Handles P Δ (feed (identity e) args) U
  cases path with
  | nil c => exact changeH (stableNF ni (anywhere it w.world.valid)) c
  | @cons _ a A B _ rest _ c _ _ entry tail =>
    obtain ⟨l, p⟩ := Uniqueness.piParts (A := sort e) (B := pi (var 0) (var 1)) c
    have j : Conv (pi a (a.ren Nat.succ)) (B.inst a) := convSub p (Tm.single a)
    have x : Handles P Δ a (sort e) := changeH ((ok w.world entry).empty ((endSort P _ e).change l)) l.symm
    intro W path
    exact expandH (consume r w.world ok x (tail.change j) endU) (feedRed (show Red (app (identity e) a) (lam a (var 0)) from .beta) rest) path

/-- If every extra entry has type H → e, it can take at most one
    argument and this argument has to be from the lower class. -/
theorem restrictK (p : Spine P (usePool M) Γ (K e) xs T)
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
  · exact (openLow P d).safe.here v (path.mono fun k => h k)
  · change A = K e at d
    subst A
    exact (h entry).safe.here v (restrictK path q)


end FrontierResearch.ClosedWorld
