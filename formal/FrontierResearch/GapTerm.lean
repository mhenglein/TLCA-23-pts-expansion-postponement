import FrontierResearch.Pivotal

namespace FrontierResearch.GapTerm
open Tm Root Regular Spines Alternating
universe u
variable {S : Type u} {P : Spec S} {K : Pool S} {Γ : List (Tm S)}
  {m n T A E a b : Tm S} {ρ : Nat → Nat} {x : Node S}

def Intro (P : Spec S) (x : Node S) :=
  ∃ L b B s, x.term = lam L b ∧ Conv x.type (pi L B) ∧
    R P (L :: x.ctx) b B ∧ R P x.ctx (pi L B) (sort s)

theorem validIntro (i : Intro P x) : Valid P .only x.ctx := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := i
  exact valid h

/-- A variable map may identify variables. It still cannot create
    a lambda head, since complete development commutes with it. -/
theorem reflect (p : Red (m.ren ρ) (lam A b)) : ∃ L c, Red m (lam L c) := by
  obtain ⟨k, q⟩ := Parallel.count p
  have move (n : Nat) (u : Tm S) :
      Delay.advance n (u.ren ρ) = (Delay.advance n u).ren ρ := by
    induction n generalizing u with
    | zero => rfl
    | succ _ ih => rw [Delay.advance, Development.renames, ih]; rfl
  obtain ⟨_, _, e, _, _⟩ := fromLam (Delay.bound q)
  rw [move] at e
  have h : Red m (Delay.advance k m) := Budget.later (Nat.zero_le k) m
  cases w : Delay.advance k m with
  | lam => rw [w] at h; exact ⟨_, _, h⟩
  | _ => rw [w] at e; cases e

theorem stable (h : Handles P Γ m T) (p : Red m n) : Handles P Γ n T :=
  fun r => h (p.trans r)

theorem down (p : Red m n) (g : F P K ⟨Γ,m,T⟩) : F P K ⟨Γ,n,T⟩ := by
  refine ⟨Subject.reduction g.1 p, g.2.1, ?_⟩
  intro Δ ρ w args U path
  exact stable (g.2.2 w path) (feedRed (p.ren ρ) args)

theorem up (p : Red m n) (d : D P Γ m T) (g : F P K ⟨Γ,n,T⟩) : F P K ⟨Γ,m,T⟩ := by
  refine ⟨d, g.2.1, ?_⟩
  intro Δ ρ w args U path
  exact expandH (g.2.2 w path) (feedRed (p.ren ρ) args)

/-- Every upper-class argument handles reductions in a valid context.
    The head does too, so a stuck head passes the upper test. -/
theorem stuck (v : Valid P .only Γ) (k : Stuck m) (h : Handles P Γ m T) :
    Test P (usePool (high P)) Γ m T := by
  intro args U path
  induction path generalizing m with
  | nil c => exact changeH h c
  | cons c _ _ z _ i =>
    obtain ⟨l, r⟩ := neutralStep k (changeH h c) ((z.2.2.here v).empty)
    exact i l r

theorem expose (g : Pivotal.Gap P x) : ∃ L b, Red x.term (lam L b) := by
  apply Classical.byContradiction
  intro no
  apply g.2
  apply close P
  refine ⟨g.1.1, g.1.2.1, ?_⟩
  intro Δ ρ w
  exact stuck w.valid (fun r => no (reflect r)) (g.1.2.2 w).empty

theorem realize (g : Pivotal.Gap P x) (v : Valid P .only x.ctx) :
    ∃ n, Red x.term n ∧ Intro P ⟨x.ctx,n,x.type⟩ := by
  obtain ⟨_, _, r⟩ := expose g
  obtain ⟨_, _, p, q, h⟩ := (g.1.2.2.here v).empty r
  obtain ⟨_, _, rfl, _, _⟩ := fromLam p
  obtain ⟨_, _, d, k, f⟩ := Repair.generation h
  exact ⟨_, r.trans p, _, _, _, _, rfl, (Conv.red q).trans (.symm (.red d)), k, f⟩

end FrontierResearch.GapTerm
