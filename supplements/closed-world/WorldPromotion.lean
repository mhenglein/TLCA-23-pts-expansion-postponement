import WorldObserve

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

open ContextStep (sh)

/-- The observer domain X is now a reduct of T. The observation is
    allowed to regain an arbitrary assignment. -/
theorem project (v : Valid P .only Γ) (h : Red T X)
    (j : Alive P (pi X (sort e) :: Γ) (app (var 0) (sh m))) :
    Handles P Γ m T := by
  intro Y d
  obtain ⟨_, p, _, a⟩ := j (.app .refl (d.ren Nat.succ))
  obtain ⟨_, _, z, b, el⟩ := fromApp p
  cases NF.var.frozen z
  rcases el with rfl | ⟨_, _, q, _⟩
  · obtain ⟨_, u, x⟩ := read a (show Lookup (pi X (sort e) :: Γ) 0
      (pi (sh X) (sort e)) from .zero)
    have w := Thin.drop v x b
    have y := b.ren Nat.pred
    have i := u.ren Nat.pred
    rw [Thin.lower] at y i
    exact ⟨_, _, y, h.trans i, w⟩
  · cases q

theorem allLists (r : Rules P e) (ok : Accepts P e) (v : World P Γ)
    (x : Upper P Γ m A) : Check P (high P) Γ m A := by
  intro xs U p endU
  obtain ⟨s, d⟩ := x.sorted
  obtain ⟨T, c, q⟩ := literal d p
  obtain ⟨_, t⟩ := q.sorted
  have g := (endU.change c.symm).good t
  obtain ⟨X, _, h, y⟩ := g.here v .refl
  have z : R P Γ (pi X (sort e)) (sort e) := UpperCall.piSort r y
  have u := ((g.change (.red h)).arrow r).extend v z
  have w := weaken u
  have j : Lookup (pi X (sort e) :: Γ) 0 (pi (sh X) (sort e)) := .zero
  have a := watchUpper r u (w.ordinary d) (x.good.move w) (q.move w) j (h.ren _) (g.move w)
  have test : Alive P (pi X (sort e) :: Γ) (app (var 0) (sh (feed m xs))) := by
    unfold sh
    rw [feedRen]
    intro V l
    exact eliminate r ok u a (upperMove x w) ((see _ _ _ _).trans l)
  intro V l
  exact changeH (project v.valid h test) c l

theorem promote (r : Rules P e) (ok : Accepts P e) : Incl (high P) (low P) := by
  intro x a
  refine close P ⟨a.typed, a.sorted, a.good, ?_⟩
  intro Δ ρ w
  exact allLists r ok w.world (upperMove a w)

end FrontierResearch.ClosedWorld
