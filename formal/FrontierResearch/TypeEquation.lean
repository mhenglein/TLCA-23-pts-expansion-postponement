import FrontierResearch.Stream

/-! Matching the open and the concrete call for a recursive type.
    The mode is uniform. Only the application lemma distinguishes
    ordinary conversion from reduction alone. -/
namespace FrontierResearch.TypeEquation
open Tm Regular Delay Descent FrontierResearch.Stream
variable {k : Mode} {Γ : List Term} {m f a x A B C H V W T U : Term}

/-- In the empty context closedness is a conclusion of typing. -/
theorem scope (h : Has P k Γ m T) (σ τ : Nat → Term)
    (e : ∀ i, i < Γ.length → σ i = τ i) : m.sub σ = m.sub τ := by
  have up {Γ : List Term} {σ τ : Nat → Term} (e : ∀ i, i < Γ.length → σ i = τ i)
      (X : Term) : ∀ i, i < (X :: Γ).length → lift σ i = lift τ i := by
    intro i h
    cases i with
    | zero => rfl
    | succ i => rw [lift, lift, e i (Nat.lt_of_succ_lt_succ h)]
  induction h generalizing σ τ with
  | ax => rfl
  | start => exact e 0 (Nat.zero_lt_succ _)
  | wk _ _ ih _ =>
    rw [sub_ren, sub_ren]
    exact ih _ _ (fun i h => e _ (Nat.succ_lt_succ h))
  | prod _ _ _ i j => rw [sub, sub, i σ τ e, j _ _ (up e _)]
  | abs _ _ i j =>
    have g := j σ τ e
    rw [sub, sub] at g
    rw [sub, sub, (Tm.pi.inj g).1, i _ _ (up e _)]
  | app _ _ i j => rw [sub, sub, i σ τ e, j σ τ e]
  | conv _ _ _ _ i _ | reduce _ _ _ i => exact i _ _ e

theorem closed (h : Has P k [] m T) : Closed m := by
  intro σ
  exact (scope h σ var (by intro i g; cases g)).trans (sub_id m)

theorem inContext (h : Has P k [] m T) (v : Valid P k Γ) (t : Closed T) :
    Has P k Γ m T := by
  have g := transport h (σ := var) (Δ := Γ) ⟨v, fun l => by cases l⟩
  rwa [sub_id, t _] at g

theorem arrowOf (a : Has P k Γ A star) (b : Has P k Γ B star) (z : Closed B) :
    Has P k Γ (pi A B) star := by
  have w := Has.wk b a
  rw [z.renames] at w
  exact .prod a w trivial

theorem applyClosed (u : Has P k Γ f (pi A B)) (g : Has P k Γ a A) (z : Closed B) :
    Has P k Γ (app f a) B := by
  have d := Has.app u g
  rwa [z.inst] at d

def Stable (T : Term) := ∀ {X}, Red T X → X = T

theorem stableStar : Stable star := fun r => r.fromSort

theorem stableVar (i : Nat) : Stable (var i) := by
  intro X p
  apply p.preserve (Q := fun t => t = var i) _ rfl
  rintro _ _ rfl g
  cases g; rfl

theorem Stable.prod (a : Stable A) (b : Stable B) : Stable (pi A B) := by
  intro X p
  obtain ⟨_, _, rfl, d, e⟩ := p.pi_inv
  rw [a d, b e]

/-- Intermediate assignments need only be convertible to the products
    used in this calculation. This is a proposition, not a typing rule. -/
def Near (k : Mode) (Γ : List Term) (m A : Term) :=
  ∃ U, Has P k Γ m U ∧ Conv U A

theorem near (d : Has P k Γ m A) : Near k Γ m A := ⟨_, d, .red .refl⟩

theorem Near.call (g : Near k Γ f (pi A B)) (d : Near k Γ a A)
    (s : Has P k Γ (pi A B) star) : Near k Γ (app f a) (B.inst a) := by
  obtain ⟨_, h, p⟩ := g
  obtain ⟨_, x, q⟩ := d
  cases k with
  | ordinary =>
    obtain ⟨_, v⟩ := domain s
    exact near (.app (.conv rfl h s p) (.conv rfl x v q))
  | only =>
    obtain ⟨_, r, t⟩ := p.join
    obtain ⟨_, _, rfl, u, v⟩ := t.pi_inv
    obtain ⟨_, l, m⟩ := (q.trans (.red u)).join
    exact ⟨_, .app (.reduce rfl h (r.trans (.pi m .refl))) (.reduce rfl x l),
      .symm (.red (v.sub (single _)))⟩

theorem Near.finish (g : Near k Γ m B) (s : Has P k Γ B star) (b : Stable B) :
    Has P k Γ m B := by
  obtain ⟨_, h, p⟩ := g
  cases k with
  | ordinary => exact .conv rfl h s p
  | only =>
    obtain ⟨_, r, q⟩ := p.join
    rw [b q] at r
    exact .reduce rfl h r

/-- H and B are closed parameters. Use B = ★ first, then the closed
    type of the polymorphic fixed point. -/
def param (H : Term) := pi (var 1) H
def body (H B : Term) := pi (var 0) (pi (param H) B)
def form (H B : Term) := pi star (body H B)
def rest (H B A : Term) := pi A (pi (pi (A.ren Nat.succ) H) B)
def call (f A a x : Term) := app (app (app f A) a) x

theorem forms (h : Has P k [] H star) (b : Has P k [] B star)
    (v : Valid P k Γ) : Has P k Γ (form H B) star := by
  have s : Has P k Γ star star := v.sorts trivial
  have a : Has P k (star :: Γ) (var 0) star := .start s
  have w := (valid a).extend a
  have t := arrowOf (Has.wk a a) (inContext h w closedStar) (closed h)
  exact .prod s (.prod (u := ()) a (arrowOf t (inContext b w closedStar) (closed b)) trivial) trivial

private theorem matchArg (f' : Has P k Γ f (pi A B)) (d : Near k Γ a A)
    (s : Has P k Γ A star) : Has P k Γ (app f a) (B.inst a) := by
  obtain ⟨_, h, q⟩ := d
  cases k with
  | ordinary => exact .app f' (.conv rfl h s q)
  | only =>
    obtain ⟨_, r, p⟩ := q.join
    exact .app (.reduce rfl f' (.pi p .refl)) (.reduce rfl h r)

private theorem first (c : Closed H) (e : Closed B) (A : Term) :
    (body H B).inst A = rest H B A := by
  simp only [body, rest, param, inst, sub, c _, e _, lift, single]

private theorem second (c : Closed H) (e : Closed B) (A a : Term) :
    (pi (pi (A.ren Nat.succ) H) B).inst a = pi (pi A H) B := by
  simp only [inst, sub, e _, c _, sub_ren A Nat.succ, single, sub_id]

/-- With the product visible, even an arbitrary closed result is
    returned literally. Reduce the second domain only. -/
theorem visible (c : Closed H) (e : Closed B) (g : Has P k Γ f (form H B))
    (y : Has P k Γ A star) (d : Near k Γ a A) (u : Has P k Γ x (pi A H)) :
    Has P k Γ (call f A a x) B := by
  have p := Has.app g y
  change Has P k Γ _ ((body H B).inst A) at p
  rw [first c e] at p
  have q := matchArg p d y
  change Has P k Γ _ ((pi (pi (A.ren Nat.succ) H) B).inst a) at q
  rw [second c e] at q
  exact applyClosed q u e

theorem run (h : Has P k [] H star) (b : Has P k [] B star) (z : Stable B)
    (g : Near k Γ f (form H B)) (y : Has P k Γ A star)
    (d : Near k Γ a A) (u : Has P k Γ x (pi A H)) :
    Has P k Γ (call f A a x) B := by
  have v := valid y
  have c := closed h
  have e := closed b
  have r := Near.call g (near y) (forms h b v)
  rw [first c e] at r
  have w := v.extend y
  have t := arrowOf (Has.wk y y) (inContext h w closedStar) c
  have s : Has P k Γ (rest H B A) star :=
    .prod y (arrowOf t (inContext b w closedStar) e) trivial
  have j := Near.call r d s
  change Near _ _ _ ((pi (pi (A.ren Nat.succ) H) B).inst a) at j
  rw [second c e] at j
  have l := Near.call j (near u)
    (arrowOf (arrowOf y (inContext h v closedStar) c) (inContext b v closedStar) e)
  rw [e.inst] at l
  exact l.finish (inContext b v closedStar) z

end FrontierResearch.TypeEquation
