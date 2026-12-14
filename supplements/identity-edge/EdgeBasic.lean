import FrontierResearch.FirstGap
import FrontierResearch.ClosedReturnIdentity

namespace FrontierResearch.IdentityEdge
open Tm Regular Root Spines Alternating Pivotal
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M : Pool S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {X Y A B T U f d k i m : Tm S} {xs : List (Tm S)}

def K (e : S) := pi (H e) (sort e)
def point (Γ : List (Tm S)) (e : S) : Node S := ⟨Γ, identity e, H e⟩

theorem atK (r : Rules P e) (v : Valid P .only Γ) : R P Γ (K e) (sort e) := by
  have a := anywhere (ClosedReturn.fixed r).2.2.1 v
  exact .prod a (.wk (v.sorts r.ax) a) (r.rule _)

theorem disjoint (c : Conv (sort e) (pi A B)) : False := by
  obtain ⟨_, p, q⟩ := c.join
  obtain ⟨_, _, rfl, _⟩ := q.pi_inv
  cases p.fromSort

theorem apart (c : Conv (H e) (K e)) : False :=
  disjoint (Uniqueness.piParts (A := sort e) (B := pi (var 0) (var 1))
    (X := H e) (Y := sort e) c).1

theorem atSort {C : Spines.Class S} (h : Handles P Γ m (sort e)) :
    Test P C Γ m (sort e) := by
  intro args U path
  cases path with
  | nil c => exact changeH h c
  | cons c => exact (disjoint c).elim

theorem stableNF (n : NF m) (a : R P Γ m T) : Handles P Γ m T := by
  intro X p
  cases n.frozen p
  exact ⟨_, _, .refl, .refl, a⟩

theorem smallK (r : Rules P e) (v : Valid P .only Γ) : Lower P Γ (K e) (sort e) := by
  have h := atK r v
  refine close P ⟨Subject.sound h, ⟨e, Subject.sound (v.sorts r.ax)⟩, ?_⟩
  intro Δ ρ w
  exact atSort (stableNF (.pi (ClosedReturn.fixed r).1 .sort) (w.only h))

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

theorem varLower {j : Nat} (x : R P Γ (var j) T) (y : D P Γ T (sort s)) :
    Lower P Γ (var j) T := by
  refine close P ⟨Subject.sound x, ⟨s, y⟩, ?_⟩
  intro Δ ρ w
  exact GapTerm.stuck w.valid (fun h => by cases NF.var.frozen h) (stableNF .var (w.only x))

end FrontierResearch.IdentityEdge
