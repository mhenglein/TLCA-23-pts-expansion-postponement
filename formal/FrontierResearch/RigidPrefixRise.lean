import FrontierResearch.RigidPrefixLoad

namespace FrontierResearch.RigidPrefix
open Tm Regular
open ResidualCall (Source Site)
universe u
variable {S : Type u} {P : Spec S} {q s t : S} {A : Tm S} {u a b g h m n w x y z : Tm S}
  {σ : Nat → Tm S} {i j k l : Nat} {H : Source S}

theorem Gain.used (h : Gain P l σ m j) (g : Fixes k l σ) :
    ∃ i n, i < k ∧ Visit P l σ i m n ∧ ¬ Covered P l (σ i) ∧ j ≤ weight P l (σ i) + n := by
  obtain ⟨i, n, x, y, z⟩ := h
  have w : ¬ Covered P l (σ i) := fun u => Nat.ne_of_gt y ((zero P _ _).mpr u)
  refine ⟨i, n, ?_, x, w, z⟩
  by_cases t : i < k
  · exact t
  have q := g (i-k)
  rw [Nat.add_sub_of_le (Nat.le_of_not_gt t)] at q
  exact (w (q.symm ▸ (Covered.var (P := P) (k := l) (i := l + (i-k))))).elim

/-- Internal growth requires the actual to enter a charged annotation,
    even after the contribution of the argument itself is counted. -/
theorem rootRise (h : weight P k (app (lam A b) a) < weight P k (b.inst a)) :
    ¬ Covered P k a ∧ ∃ j, 0 < j ∧ Visit P k (single a) 0 b j := by
  rw [weight, weight] at h
  have t : weight P (k+1) b < weight P k (b.sub (single a)) := by
    rw [← inst]
    omega
  obtain ⟨i, j, g, y, z⟩ := rising (.plug a) t
  cases i with
  | zero =>
    change 0 < weight P k a at y
    change weight P k (b.inst a) ≤ weight P k a + j at z
    exact ⟨fun u => Nat.ne_of_gt y ((zero P _ _).mpr u), j, by omega, g⟩
  | succ => cases y

theorem dropSite (s : Site H m n) (h : ¬ Accept P (k+H.ctx.length) H.ann) :
    weight P (k+H.ctx.length) H.ann < weight P k m := by
  induction s generalizing k with
  | root =>
    simp only [List.length_nil, Nat.add_zero] at h ⊢
    rw [weight, weight, paid h]
    omega
  | fn _ i | arg _ i | ann _ i | dom _ i =>
    have g := i h
    rw [weight]
    omega
  | body _ i | cod _ i =>
    simp only [Source.over, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at h ⊢
    rw [← Nat.add_assoc, Nat.add_right_comm] at h ⊢
    have g := i h
    rw [weight]
    omega

theorem riseSite (s : Site H m n) (h : weight P k m < weight P k n) :
    ¬ Covered P (k+H.ctx.length) H.arg ∧
      ∃ j, 0 < j ∧ Visit P (k+H.ctx.length) (single H.arg) 0 H.body j := by
  induction s generalizing k with
  | root => exact rootRise h
  | fn _ i | arg _ i | dom _ i =>
    rw [weight, weight] at h
    exact i (by omega)
  | ann s i =>
    have g := lower (P := P) (k := k) (l := k) fun x => Accept.red x s.event.one.red
    rw [weight, weight] at h
    exact i (by omega)
  | body _ i | cod _ i =>
    simp only [Source.over, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    rw [← Nat.add_assoc, Nat.add_right_comm]
    rw [weight, weight] at h
    apply i
    omega

end FrontierResearch.RigidPrefix
