import MarkerCall

namespace FrontierResearch.SortMarker
open Tm Regular Uniqueness OneEntry OneEntry.Label
open OneEntry.Identity (Q Rules Answer)
open ExtraArgument.Fixed (q NF)
open Guard (Clean Old changeSort back)

variable {X Y Z : OneEntry.Term} {x y f t : TermM}

variable {Γ : List TermM} {s i j : L}

theorem assigned {I : Type} {H : Spec I} {Δ m U} (h : R H Δ m U) {p}
    (e : m = sort p) : ∃ s, U = sort s := by
  induction h generalizing p with
  | ax => exact ⟨_, rfl⟩
  | reduce _ _ r ih =>
    obtain ⟨_, rfl⟩ := ih e
    exact ⟨_, r.fromSort⟩
  | @wk _ m _ _ _ _ _ ih _ =>
    cases m with
    | sort =>
      obtain ⟨_, rfl⟩ := ih rfl
      exact ⟨_, rfl⟩
    | _ => cases e
  | conv bad => cases bad
  | _ => cases e

theorem bOnly (h : R M Γ bTerm (sort s)) : s = B0 := by
  cases view (Subject.sound h) with
  | ax z c =>
    cases sortEq c
    cases s with
    | none => exact False.elim z
    | some w =>
      change Ax b w at z
      cases z
      rfl

theorem rightB (r : M.rule B0 i j) : i = B0 := by
  cases i <;> cases j <;> try exact False.elim r
  change Rules b _ _ at r
  cases r with
  | keep k => cases k; rfl

theorem bodyB (v : R M [] (pi bTerm t) (sort s)) : R M [bTerm] t bTerm := by
  obtain ⟨_, _, d, h, r⟩ := Pair.form v
  cases bOnly d
  cases rightB r
  exact h

/-- Recover the product chosen *before* the first application.
    The assignment after that application may already be a reduct. -/
theorem fromOnce (h : R M [] (once x) (pi y t)) :
    ∃ z p, Red x z ∧ Red z y ∧ t = sort p ∧ R M [] (pi z (sort p)) bTerm := by
  obtain ⟨_, _, a, _, k⟩ := Pair.appInv h
  obtain ⟨_, _, g, d, w⟩ := Repair.generation a
  obtain ⟨_, _, eq, _, f⟩ := g.pi_inv
  cases eq
  obtain ⟨E, _, r, u, _⟩ := Repair.generation (A := x.ren Nat.succ) (b := tag) d
  obtain ⟨p, rfl⟩ := assigned u (p := none) rfl
  have l := r.sub (single bTerm)
  change Red (pi ((x.ren Nat.succ).inst bTerm) (sort p)) _ at l
  rw [inst_ren_succ] at l
  have z := instantiate (bodyB w) bTyped
  have tail := (f.sub (single bTerm)).trans k
  obtain ⟨_, _, eq, left, endt⟩ := l.pi_inv
  cases endt.fromSort
  rw [eq] at tail
  obtain ⟨_, _, pair, next, last⟩ := tail.pi_inv
  cases pair
  cases last.fromSort
  change R M [] _ bTerm at z
  refine ⟨_, _, left, next, rfl, ?_⟩
  rw [← eq]
  exact z

end FrontierResearch.SortMarker
