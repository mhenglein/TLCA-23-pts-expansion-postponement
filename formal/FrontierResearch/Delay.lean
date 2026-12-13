import FrontierResearch.Development

namespace FrontierResearch.Delay
open Tm Regular Parallel Development

/-- k complete developments suffice to get below any k-round path. -/
def advance {S : Type _} : Nat → Tm S → Tm S
  | 0, t => t
  | n+1, t => advance n (dev t)

theorem bound {S : Type _} {m v : Tm S} {k : Nat} (p : Rounds k m v) :
    Red v (advance k m) := by
  have up : ∀ (n : Nat) {x y : Tm S}, Red x y → Red (advance n x) (advance n y) := by
    intro n
    induction n with
    | zero => exact fun r => r
    | succ _ ih => exact fun r => ih (mono r)
  induction p with
  | zero => exact .refl
  | next q _ ih => exact .trans ih (up _ q.triangle.red)

def P : Spec Unit := ⟨fun _ _ => True, fun _ _ _ => True⟩
def star : Tm Unit := sort ()
def tower : Nat → Tm Unit
  | 0 => star
  | n+1 => lam star (tower n)
def arrow : Nat → Tm Unit
  | 0 => star
  | n+1 => pi star (arrow n)
def feed : Nat → Tm Unit → Tm Unit
  | 0, f => f
  | n+1, f => app (feed n f) star

def slow (n : Nat) := feed n (tower n)

private theorem towerSub (n : Nat) (σ : Nat → Tm Unit) : (tower n).sub σ = tower n := by
  induction n generalizing σ with
  | zero => rfl
  | succ _ i => simp only [tower, sub, star, i]

private theorem arrowSub (n : Nat) (σ : Nat → Tm Unit) : (arrow n).sub σ = arrow n := by
  induction n generalizing σ with
  | zero => rfl
  | succ _ i => simp only [arrow, sub, star, i]

private theorem towerDev (n : Nat) : dev (tower n) = tower n := by
  induction n with
  | zero => rfl
  | succ _ i => simp only [tower, star, dev, i]

private theorem peel (n : Nat) (f : Tm Unit) : feed (n+1) f = feed n (app f star) := by
  induction n with
  | zero => rfl
  | succ _ i => rw [feed, i]; rfl

private theorem feedDev (n : Nat) (f a : Tm Unit) :
    dev (feed n (app f a)) = feed n (dev (app f a)) := by
  induction n with
  | zero => rfl
  | succ n i =>
    rw [feed, feed]
    change dev (app _ _) = app (feed n _) star
    rw [← i]
    cases n <;> rfl

theorem tick (n : Nat) : dev (slow (n+1)) = slow n := by
  rw [slow, peel, tower, feedDev, dev, towerDev, inst, towerSub]
  rfl

private theorem towerR {Γ} (v : Valid P .only Γ) (n : Nat) :
    R P Γ (arrow n) star ∧ R P Γ (tower n) (arrow n) := by
  induction n generalizing Γ with
  | zero => exact ⟨v.sorts trivial, v.sorts trivial⟩
  | succ _ i =>
    have e : R P Γ star star := v.sorts trivial
    obtain ⟨a, b⟩ := i (v.extend e)
    have h := Has.prod (u := ()) e a trivial
    exact ⟨h, .abs b h⟩

private theorem feedR {Γ f} (n : Nat) (g : R P Γ f (arrow n)) : R P Γ (feed n f) star := by
  induction n generalizing f with
  | zero => exact g
  | succ n i =>
    rw [peel]
    apply i
    have a : R P Γ star star := (valid g).sorts trivial
    have r := Has.app (B := arrow n) g a
    rwa [inst, arrowSub] at r

theorem slowR {Γ} (v : Valid P .only Γ) (n : Nat) : R P Γ (slow n) star :=
  feedR n (towerR v n).2

theorem fastEnough (n : Nat) : Rounds n (slow n) star := by
  induction n with
  | zero => exact .zero
  | succ n i =>
    have p := (Par.id (slow (n+1))).triangle
    rw [tick] at p
    exact .next p i

def call (n : Nat) := app (lam (slow n) (var 0)) star
def term (n : Nat) := lam star (call n)
def result (n : Nat) := pi star (slow n)

theorem callR {Γ} (v : Valid P .only Γ) (n : Nat) : R P Γ (call n) (slow n) := by
  have h := slowR v n
  have w : R P (slow n :: Γ) (var 0) ((slow n).ren Nat.succ) := .start h
  have p : R P Γ (pi (slow n) ((slow n).ren Nat.succ)) star := .prod h (.wk h h) trivial
  have f : R P Γ (lam (slow n) (var 0)) (pi star ((slow n).ren Nat.succ)) :=
    .reduce rfl (.abs w p) (.pi (fastEnough n).red .refl)
  have d := Has.app f (v.sorts (s := ()) (t := ()) trivial)
  rwa [inst_ren_succ] at d

theorem input (n : Nat) : R P [] (term n) (result n) := by
  have a : R P [] star star := .ax trivial
  have v := (valid a).extend a
  exact .abs (callR v n) (.prod (u := ()) a (slowR v n) trivial)

private theorem sortOnly {Γ T} (h : R P Γ star T) : T = star := by
  generalize e : star = m at h
  induction h with
  | ax => rfl
  | @wk _ m _ _ _ _ _ i _ =>
    cases m with
    | sort => rw [i rfl]
    | _ => cases e
  | reduce _ _ p i =>
    have r := i e
    rw [r, ← e] at p
    exact p.fromSort.trans e
  | conv bad => cases bad
  | _ => cases e

private theorem outputOnly {V W} {n : Nat} (q : Red (dev (term n)) V) (g : R P [] V W) :
    W = pi star star := by
  obtain ⟨_, _, rfl, a, b⟩ := Root.fromLam (A := star) (b := star) q
  cases a.fromSort
  cases b.fromSort
  obtain ⟨_, _, r, h, _⟩ := Repair.generation g
  rw [sortOnly h] at r
  obtain ⟨_, _, rfl, x, y⟩ := r.pi_inv
  rw [x.fromSort, y.fromSort]
  rfl

private theorem minimum {n k : Nat} (e : advance k (result n) = pi star star) : n ≤ k := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => exact Nat.le_refl 0
    | succ n =>
      change pi star (app _ _) = pi star (sort ()) at e
      cases e
  | succ k i =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have r : dev (result (n+1)) = result n := by rw [result, dev, tick]; rfl
      rw [advance, r] at e
      exact Nat.succ_le_succ (i e)

/-- The subject can be reduced as far as desired. Every successful
    product type still costs at least n parallel rounds. -/
theorem lower {n k : Nat} {V W} (q : Red (dev (term n)) V)
    (p : Rounds k (result n) W) (g : R P [] V W) : n ≤ k := by
  have r := bound p
  rw [outputOnly q g] at r
  obtain ⟨_, _, e, x, y⟩ := r.pi_inv
  rw [x.fromSort, y.fromSort] at e
  exact minimum e

theorem upper (n : Nat) : Rounds n (result n) (pi star star) ∧
    R P [] (dev (term n)) (pi star star) := by
  have a : R P [] star star := .ax trivial
  refine ⟨?_, .abs (.wk a a) (.prod (u := ()) a (.wk a a) trivial)⟩
  have liftPi : ∀ {k x y}, Rounds k x y → Rounds k (pi star x) (pi star y) := by
    intro k x y p
    induction p with
    | zero => exact .zero
    | next q _ i => exact .next (.pi (.id _) q) i
  exact liftPi (fastEnough n)

/-- Proper domain reduction is allowed when the developments already agree. -/
theorem alignedOne : Aligned P [] (term 1) (result 1) := by
  have a : Aligned P [] star star := .ax trivial
  have s : Aligned P [star] star star := .wk a a
  have h : Aligned P [star] (slow 1) star :=
    .app (B := star) (.abs (.wk s s) (.prod (u := ()) s (.wk s s) trivial))
      s (by intro L b e; cases e; exact .refl)
  have f : Aligned P [star] (lam (slow 1) (var 0)) (pi star (slow 1)) :=
    .reduce (.abs (.start h) (.prod (u := ()) h (.wk h h) trivial)) (.pi (fastEnough 1).red .refl)
  exact .abs (.app (B := slow 1) f s (by intro L b e; cases e; exact .refl))
    (.prod (u := ()) a h trivial)

theorem unaligned {n : Nat} (r : 1 < n) : ¬ Aligned P [] (term n) (result n) := by
  intro g
  have p : Rounds 1 (result n) (dev (result n)) := .next (Par.id _).triangle .zero
  exact Nat.not_le_of_lt r (lower .refl p (develop g))

/-- Every requested type budget fails on a closed example. -/
theorem noBudget (k : Nat) :
    ∃ m T, R P [] m T ∧
      (∀ V W, Red (dev m) V → Rounds k T W → ¬ R P [] V W) ∧
      ∃ W, Rounds (k+1) T W ∧ R P [] (dev m) W := by
  refine ⟨term (k+1), result (k+1), input _, ?_, _, (upper (k+1)).1, (upper (k+1)).2⟩
  exact fun _ _ q p g => Nat.not_succ_le_self k (lower q p g)

end FrontierResearch.Delay
