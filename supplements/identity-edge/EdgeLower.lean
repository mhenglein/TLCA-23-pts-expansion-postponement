import EdgeObserve

namespace FrontierResearch.IdentityEdge
open Tm Regular Root Spines Alternating Pivotal
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M : Pool S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {X Y A B T U f d k i m : Tm S} {xs : List (Tm S)}

open ContextStep (sh)

/-- Drop the observer. If its declared domain X expands T, join its
    recovered domain with T after strengthening. -/
theorem project (v : Valid P .only Γ) (h : Red X T)
    (j : Handles P (pi X (sort e) :: Γ) (app (var 0) (sh m)) (sort e)) :
    Handles P Γ m T := by
  intro Y d
  obtain ⟨_, _, p, _, a⟩ := j (.app .refl (d.ren Nat.succ))
  obtain ⟨_, _, z, b, el⟩ := fromApp p
  cases NF.var.frozen z
  rcases el with rfl | ⟨_, _, q, _⟩
  · obtain ⟨_, u, x⟩ := read a (show Lookup (pi X (sort e) :: Γ) 0
      (pi (sh X) (sort e)) from .zero)
    have w := Thin.drop v x b
    have y := b.ren Nat.pred
    have i := u.ren Nat.pred
    rw [Thin.lower] at y i
    obtain ⟨_, l, r⟩ := ((Conv.red h).symm.trans (.red i)).join
    exact ⟨_, _, y, l, .reduce rfl w r⟩
  · cases q

theorem allLists (r : Rules P e) (ok : Accepts P e) (v : Valid P .only Γ)
    (g : GoodType P Γ A) (x : Upper P Γ m A) : Test P (Upper P) Γ m A := by
  intro xs U p
  obtain ⟨s, d⟩ := x.2.1
  obtain ⟨T, c, q⟩ := literal d p
  obtain ⟨_, t⟩ := q.sorted
  obtain ⟨X, y, h⟩ := expandSort r v t
  have z : R P Γ (pi X (sort e)) (sort e) := .prod y (.wk (v.sorts r.ax) y) (r.rule _)
  have w := weaken v z
  have j : R P (pi X (sort e) :: Γ) (var 0) (pi (sh T) (sort e)) :=
    .reduce rfl (.start z) (.pi (h.ren Nat.succ) .refl)
  have b := moveType g w
  have a := watchUpper r (w.ordinary d) b (q.move w) j
  have u : Handles P (pi X (sort e) :: Γ) (app (var 0) (sh (feed m xs))) (sort e) := by
    unfold sh
    rw [feedRen]
    intro V l
    exact eliminate r ok w.valid b a (FirstGap.future x w) ((see _ _ _ _).trans l)
  intro V l
  exact changeH (project v h u) c l

/-- The identity test promotes every upper entry with a cofinally
    sortable assignment to the lower class. Sorts may vary at recovery. -/
theorem promote (r : Rules P e) (ok : Accepts P e) (g : GoodType P Γ A)
    (x : Upper P Γ m A) : Lower P Γ m A := by
  refine close P ⟨x.1, x.2.1, ?_⟩
  intro Δ ρ w
  exact allLists r ok w.valid (moveType g w) (FirstGap.future x w)

end FrontierResearch.IdentityEdge
