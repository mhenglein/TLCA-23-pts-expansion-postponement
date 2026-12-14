import FrontierResearch.RequestSupportMin

namespace FrontierResearch.RequestSupport
open Tm Regular FinitePlan
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {m A B T U a : Tm S} {k n i : Nat} {L : List (Node S)} {X : Node S → Prop} {x : Node S}

/-- Two older tests, allowing any head variable and literal sorts. -/
inductive Probe : Tm S → Prop
  | returned (i j : Nat) (r : S) :
      Probe (app (var i) (lam (sort r) (var (j+1))))
  | applied (i j : Nat) (r s : S) :
      Probe (app (var i) (lam (sort r) (app (var (j+1)) (sort s))))

def move (j i : Nat) := if i = j then i+1 else i

theorem changed (h : i < k) (o : Old k m) : m.ren (move i) = m.ren id := by
  apply o
  intro j g
  simp [move, show j ≠ i by omega]

theorem probe (h : Probe m) (o : Old k m) : Simple k m := by
  cases h with
  | returned i j r =>
    have e : k ≤ j := by
      apply Nat.le_of_not_lt
      intro lt
      have q := (Tm.lam.inj (Tm.app.inj (changed lt o)).2).2
      simp [ren, under, move] at q
    exact ⟨trivial, .inl (.head (Nat.succ_le_succ e)), trivial, trivial⟩
  | applied i j r s =>
    have e : k ≤ j := by
      apply Nat.le_of_not_lt
      intro lt
      have q := (Tm.app.inj (Tm.lam.inj (Tm.app.inj (changed lt o)).2).2).1
      simp [ren, under, move] at q
    have a : Drops (k+2) (sort s) := ⟨_, .refl, fun _ _ _ => rfl⟩
    exact ⟨trivial, .inl (.arg (.head (Nat.succ_le_succ e)) a), trivial, trivial, trivial⟩

/-- Even if we can first reduce each requested subject as we please, no
    trap can use just these shapes beyond any fixed context length. -/
theorem beyond (t : Trap P X) (lo : Nat) :
    ∃ x, Cone X x ∧ lo < x.ctx.length ∧ ∀ ⦃v⦄, Red x.term v → ¬ Probe v := by
  obtain ⟨x, _, c, big, _, o, block⟩ := obstruction t lo
  exact ⟨x, c, big, fun _ r p => block r (probe p (o.red r))⟩

theorem persistent (bad : ¬ EP P) (lo : Nat) :
    ∃ x, Cone (Miss P) x ∧ lo < x.ctx.length ∧ ∀ ⦃v⦄, Red x.term v → ¬ Probe v :=
  beyond (seeded bad) lo

/-- A request inside a product domain counts even with a literal codomain. -/
theorem annotation {s : S} :
    ¬ Simple k (pi (app (var 0) (lam (sort s) (var 0))) (sort s)) := by
  intro h
  rcases h.1.2.1 with c | f
  · cases c with | head h => omega
  · cases f

end FrontierResearch.RequestSupport
