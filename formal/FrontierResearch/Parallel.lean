import FrontierResearch.Root

namespace FrontierResearch.Parallel
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {a b c f m A B T U : Tm S} {n : Nat}

/-- Parallel steps count as one round even when they contract several copies. -/
inductive Rounds : Nat → Tm S → Tm S → Prop
  | zero {x} : Rounds 0 x x
  | next {k x y z} : Par x y → Rounds k y z → Rounds (k + 1) x z

theorem Rounds.red (h : Rounds n a b) : Red a b := by
  induction h with
  | zero => exact .refl
  | next p _ ih => exact p.red.trans ih

theorem Rounds.snoc (h : Rounds n a b) (p : Par b c) : Rounds (n+1) a c := by
  induction h with
  | zero => exact .next p .zero
  | next q _ ih => exact .next q (ih p)

theorem count (h : Red a b) : ∃ n, Rounds n a b := by
  apply h.preserve (Q := fun t => ∃ n, Rounds n a t) _ ⟨0, .zero⟩
  rintro _ _ ⟨k, p⟩ q
  exact ⟨k+1, p.snoc q⟩

private theorem strip (r : Red a b) (p : Par a c) : ∃ d, Par b d ∧ Red c d := by
  apply r.preserve (Q := fun t => ∃ d, Par t d ∧ Red c d) _ ⟨c, p, .refl⟩
  rintro _ _ ⟨_, q, s⟩ t
  exact ⟨_, t.triangle, s.trans q.triangle.red⟩

/-- The bound is on the path from b, regardless of how far b is from a. -/
theorem project (r : Red a b) (p : Rounds n a c) : ∃ d, Rounds n b d ∧ Red c d := by
  induction p generalizing b with
  | zero => exact ⟨_, .zero, r⟩
  | next q _ ih =>
    obtain ⟨_, t, s⟩ := strip r q
    obtain ⟨_, v, w⟩ := ih s
    exact ⟨_, .next t v, w⟩

def Reach (P : Spec S) (Γ : List (Tm S)) (U T : Tm S) :=
  ∃ V W, Red U V ∧ Red T W ∧ R P Γ V W

def One (P : Spec S) :=
  ∀ Γ m T U, R P Γ m T → Par m U → Reach P Γ U T

theorem follow (one : One P) (h : R P Γ m T) (p : Rounds n m U) : Reach P Γ U T := by
  induction n generalizing m U T with
  | zero => cases p; exact ⟨_, _, .refl, .refl, h⟩
  | succ n ih =>
    cases p with
    | next q t =>
      obtain ⟨_, _, r, s, g⟩ := one _ _ _ _ h q
      obtain ⟨_, v, w⟩ := project r t
      obtain ⟨_, _, u, l, hu⟩ := ih g v
      exact ⟨_, _, w.trans u, s.trans l, hu⟩

theorem criterion : EP P ↔ One P := by
  constructor
  · intro ep Γ m T U h p
    obtain ⟨_, r, g⟩ := Repair.drop (ep _ _ _ (Subject.reduction (Subject.sound h) p.red))
    exact ⟨_, _, .refl, r, g⟩
  · intro one
    apply Root.sufficient
    intro Γ A b a T U h r
    obtain ⟨k, p⟩ := count r
    exact follow one h (.next (.beta (.id _) (.id _)) p)

open Application
variable {Δ : List (Tm S)} {X Y : Tm S}

/-- One simultaneous development of the two components of an introduced
    lambda. No applications, trailing type changes or arbitrary paths here. -/
def Lambdas (P : Spec S) :=
  ∀ Γ Δ A b B s, Narrow P Γ Δ → R P (A :: Γ) b B → R P Γ (pi A B) (sort s) →
    Reach P Δ (lam (dev A) (dev b)) (pi A B)

theorem necessary (ep : EP P) : Lambdas P := by
  intro Γ Δ A b B s h g q
  have d := Subject.narrow h (Subject.sound (.abs g q))
  have p : Par (lam A b) (lam (dev A) (dev b)) := .lam (Par.id A).triangle (Par.id b).triangle
  obtain ⟨_, r, k⟩ := Repair.drop (ep _ _ _ (Subject.parallel d p))
  exact ⟨_, _, .refl, r, k⟩

theorem Reach.reduce (h : Reach P Γ U A) (r : Red A B) : Reach P Γ U B := by
  obtain ⟨_, _, q, s, g⟩ := h
  obtain ⟨_, m, l⟩ := Conv.join (.trans (.symm (.red r)) (.red s))
  exact ⟨_, _, q, m, .reduce rfl g l⟩

private theorem lambdaStep (l : Lambdas P) (h : Narrow P Γ Δ)
    (g : R P Γ (lam A b) T) (p : Par (lam A b) U) : Reach P Δ U T := by
  obtain ⟨E, t, r, gb, gp⟩ := Repair.generation g
  apply Reach.reduce _ r
  obtain ⟨_, _, q, s, k⟩ := l _ _ _ _ _ _ h gb gp
  exact ⟨_, _, p.triangle.red.trans q, s, k⟩

/-- Only the first round may change context. Every repaired function
    remains a lambda, so the same restricted test covers all later rounds. -/
theorem lambdaPath (l : Lambdas P) (h : Narrow P Γ Δ)
    (g : R P Γ (lam A b) T) (r : Red (lam A b) U) : Reach P Δ U T := by
  obtain ⟨k, p⟩ := count r
  clear r
  induction k generalizing Γ A b T U with
  | zero => cases p; exact lambdaStep l h g (.id _)
  | succ k ih =>
    cases p with
    | next q t =>
      obtain ⟨V, _, w, s, j⟩ := lambdaStep l h g q
      obtain ⟨_, _, rfl, _, _⟩ := Root.fromLam (q.red.trans w)
      obtain ⟨_, v, u⟩ := project w t
      obtain ⟨_, _, y, z, d⟩ := ih .same j v
      exact ⟨_, _, u.trans y, s.trans z, d⟩

/-- Request the argument's actual type as a reduct of the annotation.
    Generation then gives a binder that accepts the argument exactly. -/
theorem contract (l : Lambdas P) (h : Narrow P Γ Δ)
    (gf : R P Γ (lam X b) (pi A B)) (pb : Par b Y)
    (ga : Reach P Δ U A) (au : Red a U) : Reach P Δ (Y.inst U) (B.inst a) := by
  obtain ⟨d, W, ud, aw, hd⟩ := ga
  obtain ⟨E, _, source, _, _⟩ := Repair.generation gf
  obtain ⟨_, _, eq, xa, _⟩ := source.pi_inv
  cases eq
  have r : Red (lam X b) (lam W Y) := .lam (xa.trans aw) pb.red
  obtain ⟨_, _, q, s, j⟩ := lambdaPath l h gf r
  obtain ⟨L, z, rfl, wl, yz⟩ := Root.fromLam q
  obtain ⟨_, C, rfl, _, bc⟩ := s.pi_inv
  obtain ⟨F, _, gen, gz, _⟩ := Repair.generation j
  obtain ⟨_, _, eq, _, fc⟩ := gen.pi_inv
  cases eq
  have body := instantiate gz (.reduce rfl hd wl)
  exact ⟨z.inst d, C.inst d,
    (yz.sub (single U)).trans (Root.arg z ud),
    (bc.sub (single a)).trans (Root.arg C (au.trans ud)),
    .reduce rfl body (fc.sub (single d))⟩

private theorem weaken {Z : Tm S} {s : S} (hx : R P Γ Z (sort s))
    (h : Narrow P (Z :: Γ) Δ) (p : Par (m.ren Nat.succ) U)
    (i : ∀ {Ξ v}, Narrow P Γ Ξ → Par m v → Reach P Ξ v T) :
    Reach P Δ U (T.ren Nat.succ) := by
  obtain ⟨_, k, rfl⟩ := Subject.pull _ _ p
  cases h with
  | same =>
    obtain ⟨_, _, q, r, g⟩ := i .same k
    exact ⟨_, _, q.ren _, r.ren _, .wk g hx⟩
  | cons n _ hy =>
    obtain ⟨_, _, q, r, g⟩ := i n k
    exact ⟨_, _, q.ren _, r.ren _, .wk g hy⟩

theorem liftStep (l : Lambdas P) (g : R P Γ m T) (h : Narrow P Γ Δ)
    (p : Par m U) : Reach P Δ U T := by
  induction g generalizing Δ U with
  | ax ax =>
    cases p
    exact ⟨_, _, .refl, .refl, (h.validTarget (valid (.ax ax))).sorts ax⟩
  | start d =>
    cases p
    obtain ⟨_, k, q⟩ := h.lookup .zero
    exact ⟨_, _, .refl, q, (h.validTarget (valid (.start d))).vars k⟩
  | wk _ hx i _ => exact weaken hx h p i
  | prod _ _ rule i j =>
    cases p with
    | pi pa pb =>
      obtain ⟨_, _, r, s, ha⟩ := i h pa
      cases s.fromSort
      obtain ⟨_, _, v, w, hb⟩ := j (.cons h (pa.red.trans r) ha) pb
      cases w.fromSort
      exact ⟨_, _, .pi r v, .refl, .prod ha hb rule⟩
  | abs gb gp => exact lambdaStep l h (.abs gb gp) p
  | @app Γ f a X Y gf _ i j =>
    cases p with
    | beta pb pa => exact contract l h gf pb (j h pa) pa.red
    | app pf pa =>
      obtain ⟨_, _, r, s, hg⟩ := i h pf
      obtain ⟨_, _, t, w, ha⟩ := j h pa
      obtain ⟨_, C, rfl, e, b⟩ := s.pi_inv
      obtain ⟨_, u, v⟩ := Conv.join (.trans (.symm (.red e)) (.red w))
      exact ⟨_, _, .app r t, (b.sub (single a)).trans (Root.arg C (pa.red.trans t)),
        .app (.reduce rfl hg (.pi u .refl)) (.reduce rfl ha v)⟩
  | conv bad => cases bad
  | reduce _ _ r i => exact (i h p).reduce r

theorem binderCriterion : EP P ↔ Lambdas P := by
  refine ⟨necessary, fun l => criterion.mpr ?_⟩
  exact fun _ _ _ _ g p => liftStep l g .same p

end FrontierResearch.Parallel
