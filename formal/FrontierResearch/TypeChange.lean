import FrontierResearch.RootSubst

namespace FrontierResearch.TypeChange
open Tm Regular Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B X Y T U m n a b : Tm S} {s : S}

/-- The only leaves are sorts. No assertion about the normalizability
    of other types in the system is involved. -/
inductive Tree : Tm S → Prop
  | leaf {p : S} : Tree (sort p)
  | node {L E : Tm S} : Tree L → Tree E → Tree (pi L E)

theorem Tree.closed (h : Tree T) (σ : Nat → Tm S) : T.sub σ = T := by
  induction h generalizing σ with
  | leaf => rfl
  | node _ _ i j => simp only [sub, i, j]

theorem Tree.fixed (h : Tree T) (ρ : Nat → Nat) : T.ren ρ = T := by
  rw [ren_as_sub, h.closed]

theorem Tree.normal (h : Tree T) (r : Red T U) : U = T := by
  induction h generalizing U with
  | leaf => exact r.fromSort
  | node _ _ i j =>
    obtain ⟨_, _, rfl, d, b⟩ := r.pi_inv
    rw [i d, j b]

/-- A tree retains the actual formation sorts in any valid context.
    Even an empty target context is allowed. -/
theorem Tree.restore (h : Tree T) (v : Valid P .only Δ) (d : D P Γ T U) :
    ∃ s, Red U (sort s) ∧ R P Δ T (sort s) := by
  induction h generalizing Γ Δ U with
  | leaf =>
    cases view d with
    | ax a c =>
      obtain ⟨_, l, r⟩ := c.join
      rw [l.fromSort] at r
      exact ⟨_, r, v.sorts a⟩
  | node _ _ i j =>
    cases view d with
    | prod a b rule c =>
      obtain ⟨_, x, w⟩ := i v a
      cases x.fromSort
      obtain ⟨_, y, z⟩ := j (v.extend w) b
      cases y.fromSort
      obtain ⟨_, l, r⟩ := c.join
      rw [l.fromSort] at r
      exact ⟨_, r, .prod w z rule⟩

/-- Replace disjoint subterms by trees to which they reduce. All
    surrounding syntax is allowed, including annotations and bodies. -/
inductive Change : Tm S → Tm S → Prop
  | var {i : Nat} : Change (var i) (var i)
  | sort {p : S} : Change (sort p) (sort p)
  | app {f g a b : Tm S} : Change f g → Change a b → Change (app f a) (app g b)
  | lam {A X b c : Tm S} : Change A X → Change b c → Change (lam A b) (lam X c)
  | pi {A X B Y : Tm S} : Change A X → Change B Y → Change (pi A B) (pi X Y)
  | hit {f a T : Tm S} : Red (app f a) T → Tree T → Change (app f a) T

theorem Change.same (T : Tm S) : Change T T := by
  induction T with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j

theorem Change.red (h : Change T U) : Red T U := by
  induction h with
  | var | sort => exact .refl
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i j
  | pi _ _ i j => exact .pi i j
  | hit r _ => exact r

theorem Change.tree (r : Red T U) (t : Tree U) : Change T U := by
  induction T generalizing U with
  | var i =>
    have e : U = Tm.var i := r.preserve (Q := fun z => z = Tm.var i)
      (by rintro _ _ rfl h; cases h; rfl) rfl
    cases e; exact .var
  | sort => cases r.fromSort; exact .sort
  | lam =>
    obtain ⟨_, _, rfl, _⟩ := Root.fromLam r
    cases t
  | pi _ _ i j =>
    obtain ⟨_, _, rfl, x, y⟩ := r.pi_inv
    cases t with | node u v => exact .pi (i x u) (j y v)
  | app => exact .hit r t

theorem Change.ren (h : Change T U) (ρ : Nat → Nat) :
    Change (T.ren ρ) (U.ren ρ) := by
  induction h generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app (i _) (j _)
  | lam _ _ i j => exact .lam (i _) (j _)
  | pi _ _ i j => exact .pi (i _) (j _)
  | hit p t => exact tree (p.ren _) (by rw [t.fixed]; exact t)

theorem Change.pull (h : Change (T.ren Nat.succ) U) :
    ∃ V, Change T V ∧ U = V.ren Nat.succ := by
  have v := h.ren Nat.pred
  rw [Thin.lower] at v
  refine ⟨_, v, ?_⟩
  have w := Thin.through (ρ := id) (τ := fun i => Nat.succ (Nat.pred i)) h.red
    (by rw [ren_ren, ren_ren]; rfl)
  rw [ren_ren, ← w, ren_as_sub]
  exact (sub_id _).symm

theorem Change.sub (h : Change T U) {σ τ : Nat → Tm S}
    (g : ∀ i, Change (σ i) (τ i)) : Change (T.sub σ) (U.sub τ) := by
  have up : ∀ {σ τ : Nat → Tm S}, (∀ i, Change (σ i) (τ i)) →
      ∀ i, Change (lift σ i) (lift τ i) := by
    intro σ τ k i
    cases i with
    | zero => exact .var
    | succ i => exact (k i).ren _
  induction h generalizing σ τ with
  | var => exact g _
  | sort => exact .sort
  | app _ _ i j => exact .app (i g) (j g)
  | lam _ _ i j => exact .lam (i g) (j (up g))
  | pi _ _ i j => exact .pi (i g) (j (up g))
  | hit r t =>
    rw [t.closed, ← t.closed σ]
    exact tree (r.sub σ) (by rw [t.closed]; exact t)

theorem Change.inst (h : Change m n) (g : Change a b) :
    Change (m.inst a) (n.inst b) := by
  apply h.sub (σ := single a) (τ := single b)
  intro i; cases i with
  | zero => exact g
  | succ => exact .var

private theorem cross (h : Change T U) (p : Par T X) :
    ∃ Y, Change X Y ∧ Red U Y := by
  induction h generalizing X with
  | var => cases p; exact ⟨_, .var, .refl⟩
  | sort => cases p; exact ⟨_, .sort, .refl⟩
  | pi _ _ i j =>
    cases p with
    | pi l r =>
      obtain ⟨_, g, a⟩ := i l
      obtain ⟨_, d, b⟩ := j r
      exact ⟨_, .pi g d, .pi a b⟩
  | lam _ _ i j =>
    cases p with
    | lam l r =>
      obtain ⟨_, g, a⟩ := i l
      obtain ⟨_, d, b⟩ := j r
      exact ⟨_, .lam g d, .lam a b⟩
  | app _ _ i j =>
    cases p with
    | app l r =>
      obtain ⟨_, g, a⟩ := i l
      obtain ⟨_, d, b⟩ := j r
      exact ⟨_, .app g d, .app a b⟩
    | beta l r =>
      obtain ⟨_, g, a⟩ := i (.lam (.id _) l)
      obtain ⟨_, d, b⟩ := j r
      cases g with
      | lam _ w => exact ⟨_, w.inst d, (Red.app a b).trans .beta⟩
  | hit r t =>
    obtain ⟨_, l, q⟩ := Conv.join ((Conv.red p.red).symm.trans (.red r))
    cases t.normal q
    exact ⟨_, .tree l t, .refl⟩

theorem Change.project (h : Change T U) (r : Red T X) :
    ∃ Y, Change X Y ∧ Red U Y := by
  apply r.preserve (Q := fun z => ∃ y, Change z y ∧ Red U y) _ ⟨_, h, .refl⟩
  rintro _ _ ⟨_, g, d⟩ p
  obtain ⟨_, c, v⟩ := cross g p
  exact ⟨_, c, d.trans v⟩

theorem Change.trans (h : Change T U) (k : Change U X) : Change T X := by
  induction h generalizing X with
  | var | sort => exact k
  | pi _ _ i j => cases k with | pi a b => exact .pi (i a) (j b)
  | lam _ _ i j => cases k with | lam a b => exact .lam (i a) (j b)
  | app l p i j =>
    cases k with
    | app a b => exact .app (i a) (j b)
    | hit r t => exact .hit ((Red.app l.red p.red).trans r) t
  | hit r t => cases t.normal k.red; exact .hit r t

end FrontierResearch.TypeChange
