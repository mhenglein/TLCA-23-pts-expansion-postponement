import FrontierResearch.VisibleArgument

namespace FrontierResearch.VisibleArgument
open Tm Regular
open ContextStep (sh)
open HeadCall (CanType)
open MarkedStop (Hide)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p s t : S}
  {T U m n f g H a b c : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

def Shows (i : Nat) (m : Tm S) := ∃ U, Red m U ∧ Seen (i+1) 0 U

theorem Shows.red (h : Shows i m) (r : Red m n) : Shows i n := by
  obtain ⟨_, a, b⟩ := h
  obtain ⟨_, s, t⟩ := ((Conv.red r).symm.trans (.red a)).join
  exact ⟨_, s, b.red t⟩

theorem Shows.conv (h : Shows i m) (r : Conv m n) : Shows i n := by
  obtain ⟨_, a, b⟩ := r.join
  obtain ⟨_, u, w⟩ := h.red a
  exact ⟨_, b.trans u, w⟩

theorem Shows.map (h : Shows i m) (x : σ i = var j) : Shows j (m.sub (lift σ)) := by
  obtain ⟨_, a, b⟩ := h
  exact ⟨_, a.sub _, b.sub (by rw [lift, x]; rfl) rfl⟩

theorem Shows.hide (h : Shows i m) (u : Hide 0 m n) : Shows i n := by
  obtain ⟨_, a, b⟩ := h
  obtain ⟨_, g, x⟩ := u.projectThrough a
  exact ⟨_, x, b.hide (by omega) g⟩

theorem Seen.diff (u : Seen i 0 m) : m.ren id ≠ m.ren (fun j => if j = 0 then 1 else j) := by
  induction u with
  | here => intro t; cases (Tm.app.inj t).2
  | more _ l => exact fun t => l (Tm.app.inj t).1

theorem Shows.read (h : Shows i m) (x : R P Γ (m.inst a) T) : CanType P Γ a := by
  obtain ⟨_, a, b⟩ := h
  exact MarkedStop.readOccurrence x (fun t => b.diff (Thin.through a t))

open Development Parallel Delay

theorem choose (u : Shows i (m.ren Nat.pred)) (a b : Tm S) :
    Shows i (m.sub (lift (single a))) ∨ Shows i (m.inst (sh b)) := by
  obtain ⟨_, r, h⟩ := u
  obtain ⟨k, w⟩ := count r
  have y := h.red (Delay.bound w)
  have e (n) (m : Tm S) : advance n (m.ren Nat.pred) = (advance n m).ren Nat.pred := by
    induction n generalizing m with
    | zero => rfl
    | succ n j => rw [advance, renames, j]; rfl
  rw [e] at y
  obtain ⟨j, l, f, g, v⟩ := y.pull
  have p : Red m (advance k m) := Budget.later (Nat.zero_le k) m
  simp only [Nat.pred_eq_sub_one] at f g
  have a₁ : j = i+2 := by omega
  subst j
  have a₂ : l = 0 ∨ l = 1 := by omega
  rcases a₂ with rfl|rfl
  · exact .inl ⟨_, p.sub _, v.sub rfl rfl⟩
  · exact .inr ⟨_, p.sub _, v.sub rfl rfl⟩

/-- The other arguments need not even have normal forms. -/
theorem project (h : Shows i m) (r : Red (m.inst a) U) :
    ∃ b G : Tm S, Red a b ∧ Shows i G ∧ U = G.inst b := by
  refine Erasing.iterate (G := fun v => ∃ b G : Tm S, Red a b ∧ Shows i G ∧ v = G.inst b)
    ?_ r ⟨a, m, .refl, h, rfl⟩
  rintro _ v s ⟨b, G, p, g, rfl⟩
  rcases MarkedStop.separate s with ⟨_, u, e⟩ | ⟨c, H, j, l, e, f⟩
  · exact ⟨_, _, p, u.elim g.red g.hide, e⟩
  · rw [← l] at g
    rcases choose g b c with a | a
    · exact ⟨_, _, p.trans j, a, e⟩
    · exact ⟨_, _, p, a, f⟩

end FrontierResearch.VisibleArgument
