import FrontierResearch.DependentRead

namespace FrontierResearch.DependentRead
open Tm Regular
open ContextStep (sh)
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {e p s t : S} {A B C U G : Tm S} {u v a b c d f g h m n r w x y : Tm S}
  {σ : Nat → Tm S} {j k l : Nat}

variable {path : Address}

open Development Parallel Delay

theorem choose (u : Follows path (m.ren Nat.pred)) (a b : Tm S) :
    Follows path (m.sub (lift (single a))) ∨ Follows path (m.inst (sh b)) := by
  obtain ⟨_, r, h⟩ := u
  obtain ⟨k, w⟩ := count r
  have y := h.red (Delay.bound w)
  have e (n) (m : Tm S) : advance n (m.ren Nat.pred) = (advance n m).ren Nat.pred := by
    induction n generalizing m with
    | zero => rfl
    | succ n j => rw [advance, renames, j]; rfl
  rw [e] at y
  obtain ⟨l, g, v⟩ := y.pull
  have p : Red m (advance k m) := Budget.later (Nat.zero_le k) m
  simp only [Nat.pred_eq_sub_one] at g
  have a₂ : l = 0 ∨ l = 1 := by omega
  rcases a₂ with rfl|rfl
  · exact .inl ⟨_, p.sub _, v.sub rfl⟩
  · exact .inr ⟨_, p.sub _, v.sub rfl⟩

/-- The product domains need not even have normal forms. -/
theorem project (h : Follows path m) (r : Red (m.inst a) U) :
    ∃ b G : Tm S, Red a b ∧ Follows path G ∧ U = G.inst b := by
  refine Erasing.iterate (G := fun v => ∃ b G : Tm S, Red a b ∧ Follows path G ∧ v = G.inst b)
    ?_ r ⟨a, m, .refl, h, rfl⟩
  rintro _ v s ⟨b, G, p, g, rfl⟩
  rcases MarkedStop.separate s with ⟨_, u, e⟩ | ⟨c, H, j, l, e, f⟩
  · exact ⟨_, _, p, u.elim g.red g.hide, e⟩
  · rw [← l] at g
    rcases choose g b c with a | a
    · exact ⟨_, _, p.trans j, a, e⟩
    · exact ⟨_, _, p, a, f⟩

theorem Follows.map (x : Follows path m) (σ : Nat → Tm S) :
    Follows path (m.sub (lift σ)) := by
  obtain ⟨_, t, v⟩ := x
  exact ⟨_, t.sub _, v.sub rfl⟩

theorem Follows.last (x : Follows .leaf m) (h : m.inst b = pi A B) : pi A B = b := by
  obtain ⟨_, t, v⟩ := x
  cases v
  cases m with
  | var j => cases NF.var.frozen t; exact h.symm
  | pi =>
    obtain ⟨_, _, eq, _⟩ := t.pi_inv
    cases eq
  | _ => cases h

theorem Follows.next (x : Follows (.down path) m) (h : m.inst b = pi A B) (a : Tm S) :
    ∃ G, Follows path G ∧ B.inst a = G.inst b := by
  obtain ⟨_, t, v⟩ := x
  cases v with
  | down d =>
    cases m with
    | var j => cases NF.var.frozen t
    | pi C D =>
      obtain ⟨_, _, eq, _, w⟩ := t.pi_inv
      cases eq
      cases h
      refine ⟨D.inst (sh a), ⟨_, w.sub _, d.sub rfl⟩, ?_⟩
      change _ = (D.inst (sh a)).sub (single b)
      rw [sub_inst]
      exact congrArg ((D.sub (lift (single b))).inst) (inst_ren_succ a b).symm
    | _ => cases h

end FrontierResearch.DependentRead
