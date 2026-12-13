import FrontierResearch.Pivotal
import FrontierResearch.TypeChange

namespace FrontierResearch.TreeGap
open Tm Alternating Spines Pivotal TypeChange
universe u
variable {S : Type u} {P : Spec S} {T U X : Tm S} {x : Node S}
  {Γ : List (Tm S)} {args : List (Tm S)}

/-- A convertible term reaches the same tree, since the tree is normal. -/
theorem reach (t : Tree T) (c : Conv X T) : Red X T := by
  obtain ⟨_, l, r⟩ := c.join
  rwa [t.normal r] at l

/-- At a tree, every list over the larger class already uses only
    the smaller class. The two children serve different inductions. -/
theorem restrict (t : Tree T) (r : Red X T)
    (path : Spine P (usePool (high P)) Γ X args U) :
    Spine P (usePool (low P)) Γ X args U := by
  induction t generalizing Γ X args U with
  | leaf =>
    cases path with
    | nil q => exact .nil q
    | cons q =>
      obtain ⟨_, _, eq, _⟩ := (reach .leaf (q.symm.trans (.red r))).pi_inv
      cases eq
  | @node L E l e il ie =>
    cases path with
    | nil q => exact .nil q
    | @cons _ a A B _ _ _ q d g h tail =>
      obtain ⟨_, _, eq, u, v⟩ := (reach (.node l e) (q.symm.trans (.red r))).pi_inv
      cases eq
      have k : Red (B.inst a) E := by
        have p := v.sub (single a)
        rwa [e.closed] at p
      refine .cons q d g ?_ (ie k tail)
      apply close P
      refine ⟨h.1, h.2.1, ?_⟩
      intro Δ ρ w xs Z path j p
      have f := u.ren ρ
      rw [l.fixed] at f
      exact h.2.2 w (il f path) p

theorem lower (t : Tree T) (r : Red x.type T) (h : high P x) : low P x := by
  apply close P
  refine ⟨h.1, h.2.1, ?_⟩
  intro Δ ρ w xs U path j p
  have f := r.ren ρ
  rw [t.fixed] at f
  exact h.2.2 w (restrict t f path) p

theorem excluded (h : Gap P x) (t : Tree T) (c : Conv x.type T) : False :=
  h.2 (lower t (reach t c) h.1)

end FrontierResearch.TreeGap
