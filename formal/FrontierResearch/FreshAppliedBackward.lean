import FrontierResearch.FreshAppliedMask

namespace FrontierResearch.FreshApplied
open Tm Regular
open Uniqueness (view)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q r t : S}
  {B X Y T U f g b c a d m n z w : Tm S} {i j k l : Nat}

theorem Mask.back (h : Mask e m n) (v : Red n b) : ∃ a, Red m a ∧ Mask e a b := by
  induction v generalizing m with
  | refl => exact ⟨_, .refl, h⟩
  | trans _ _ i j =>
    obtain ⟨_, t, a⟩ := i h
    obtain ⟨_, r, b⟩ := j a
    exact ⟨_, t.trans r, b⟩
  | beta =>
    cases h with
    | @app _ _ a _ f p =>
      cases f with
      | lam _ g => exact ⟨_, .beta, g.inst p⟩
      | eta r u =>
        have t := r.sub (single a)
        rw [← Tm.inst, atVarInst] at t
        exact ⟨_, t, u.inst p⟩
  | app _ _ i j =>
    cases h with
    | app p q =>
      obtain ⟨_, t, a⟩ := i p
      obtain ⟨_, r, b⟩ := j q
      exact ⟨_, .app t r, .app a b⟩
  | pi d g i j =>
    cases h with
    | tree => cases d.fromSort; cases g.fromSort; exact ⟨_, .refl, .tree⟩
    | pi p q =>
      obtain ⟨_, t, a⟩ := i p
      obtain ⟨_, r, b⟩ := j q
      exact ⟨_, .pi t r, .pi a b⟩
  | lam d _ i j =>
    cases h with
    | lam p q =>
      obtain ⟨_, t, a⟩ := i p
      obtain ⟨_, r, b⟩ := j q
      exact ⟨_, .lam t r, .lam a b⟩
    | eta k c =>
      cases d.fromSort
      obtain ⟨_, r, b⟩ := j c
      exact ⟨_, .refl, .eta (k.trans r) b⟩

theorem Mask.literal (h : Mask e m n) (x : Chain p n) (v : p ≠ e) : Chain p m := by
  induction x generalizing m with
  | last =>
    cases h with
    | sort => exact .last
    | cut => exact (v rfl).elim
  | prod b j =>
    cases h with
    | pi _ q => exact .prod (j q)
    | tree => cases b; exact (v rfl).elim

theorem Mask.reflect (h : Mask e m n) (x : Ends n p) (v : p ≠ e) : Ends m p := by
  obtain ⟨_, r, l⟩ := x
  obtain ⟨_, k, t⟩ := h.back r
  exact ⟨_, k, t.literal l v⟩

/-- The domain of an R function and the assignment of its argument
    result from two changes of the same old type. Ordinary typing of
    the application forces agreement, even without functionality. -/
theorem domains (w : Fresh P e) (h : Mask e T X) (k : Mask e T Y)
    (g : D P Γ f (pi X B)) (y : D P Γ a Y) (d : D P Γ (app f a) U) : Conv Y X := by
  cases view d with
  | app t u _ =>
    obtain ⟨_, _, r, p⟩ := SortPaths.commonDomain g t
    obtain ⟨_, _, eq, q, _⟩ := r.pi_inv
    cases eq
    have c := (Conv.red q).trans (.symm (.red p))
    apply Classical.byContradiction
    intro no
    obtain ⟨_, _, n, j, b, l⟩ := clash y u (fun i => no (i.trans c))
    obtain ⟨v, z⟩ := outside w j n
    exact n ((k.reflect b v).unique (h.reflect (l.change c) z))

end FrontierResearch.FreshApplied
