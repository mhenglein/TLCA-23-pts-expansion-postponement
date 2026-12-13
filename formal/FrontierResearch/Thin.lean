import FrontierResearch.Pair

namespace FrontierResearch.Thin
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B m n T : Tm S} {p : S} {ρ τ : Nat → Nat}

private theorem both (f : Tm S → Tm S → Tm S) (a : A = B) (b : m = n) :
    f A m = f B n := by cases a; cases b; rfl

/-- If two renamings agree on a term, they agree on every reduct. -/
theorem through (h : Red m n) (e : m.ren ρ = m.ren τ) : n.ren ρ = n.ren τ := by
  induction h generalizing ρ τ with
  | refl => exact e
  | trans _ _ i j => exact j (i e)
  | beta =>
    have k := Tm.app.inj e
    rw [ren_inst, ren_inst, (Tm.lam.inj k.1).2, k.2]
  | app _ _ i j =>
    have k := Tm.app.inj e
    exact both app (i k.1) (j k.2)
  | lam _ _ i j =>
    have k := Tm.lam.inj e
    exact both lam (i k.1) (j k.2)
  | pi _ _ i j =>
    have k := Tm.pi.inj e
    exact both pi (i k.1) (j k.2)

/-- The positions retained are precisely the ones on which ρ and τ agree.
    Retaining a variable retains the variables in its declared type. -/
private def Closed (Γ : List (Tm S)) (ρ τ : Nat → Nat) :=
  ∀ {i X}, Lookup Γ i X → ρ i = τ i → X.ren ρ = X.ren τ

private structure Images (P : Spec S) (Γ Δ : List (Tm S)) (ρ τ : Nat → Nat) : Prop where
  valid : Valid P .only Δ
  vars : ∀ {i X}, Lookup Γ i X → ρ i = τ i → R P Δ (var (ρ i)) (X.ren ρ)

private theorem shifted (m : Tm S) (ρ : Nat → Nat) :
    (m.ren Nat.succ).ren (under ρ) = (m.ren ρ).ren Nat.succ := by
  rw [ren_ren, ren_ren]; rfl

private theorem Closed.extend (h : Closed Γ ρ τ) (e : A.ren ρ = A.ren τ) :
    Closed (A :: Γ) (under ρ) (under τ) := by
  intro i X v c
  cases v with
  | zero => rw [shifted, shifted, e]
  | succ k => rw [shifted, shifted, h k (Nat.succ.inj c)]

private theorem Images.extend (h : Images P Γ Δ ρ τ) (d : R P Δ (A.ren ρ) (sort p)) :
    Images P (A :: Γ) (A.ren ρ :: Δ) (under ρ) (under τ) where
  valid := h.valid.extend d
  vars v e := by
    cases v with
    | zero => rw [shifted]; exact .start d
    | succ k => rw [shifted]; exact .wk (h.vars k (Nat.succ.inj e)) d

private theorem Closed.tail (h : Closed (A :: Γ) ρ τ) :
    Closed Γ (fun i => ρ (i+1)) (fun i => τ (i+1)) := by
  intro i X v e
  have a := h (.succ v) e
  rwa [ren_ren, ren_ren] at a

private theorem Images.tail (h : Images P (A :: Γ) Δ ρ τ) :
    Images P Γ Δ (fun i => ρ (i+1)) (fun i => τ (i+1)) where
  valid := h.valid
  vars v e := by
    have a := h.vars (.succ v) e
    rwa [ren_ren] at a

/-- Compute agreement of assigned types before asking for any typing
    in Δ. At abstraction this lets us transport the product proof first. -/
private theorem move (h : R P Γ m T) (l : Closed Γ ρ τ) (e : m.ren ρ = m.ren τ) :
    T.ren ρ = T.ren τ ∧ ∀ {Δ}, Images P Γ Δ ρ τ → R P Δ (m.ren ρ) (T.ren ρ) := by
  induction h generalizing ρ τ with
  | ax r => exact ⟨rfl, fun k => k.valid.sorts r⟩
  | start => exact ⟨l .zero (Tm.var.inj e), fun k => k.vars .zero (Tm.var.inj e)⟩
  | wk _ _ i _ =>
    rw [ren_ren, ren_ren] at e
    rw [ren_ren, ren_ren, ren_ren]
    obtain ⟨a, b⟩ := i l.tail e
    exact ⟨a, fun k => b k.tail⟩
  | prod _ _ r i j =>
    have a := Tm.pi.inj e
    refine ⟨rfl, ?_⟩
    intro Δ k
    have d := (i l a.1).2 k
    exact .prod d ((j (l.extend a.1) a.2).2 (k.extend d)) r
  | abs _ _ i j =>
    have a := Tm.lam.inj e
    obtain ⟨b, body⟩ := i (l.extend a.1) a.2
    have eq := both pi a.1 b
    refine ⟨eq, ?_⟩
    intro Δ k
    have w := (j l eq).2 k
    obtain ⟨_, d⟩ := domain w
    exact .abs (body (k.extend d)) w
  | app _ _ i j =>
    have a := Tm.app.inj e
    obtain ⟨b, fn⟩ := i l a.1
    rw [ren_inst, ren_inst]
    exact ⟨both inst (Tm.pi.inj b).2 a.2, fun k => .app (fn k) ((j l a.2).2 k)⟩
  | reduce _ _ r i =>
    obtain ⟨b, t⟩ := i l e
    exact ⟨through r b, fun k => .reduce rfl (t k) (r.ren _)⟩
  | conv bad => cases bad

private def other : Nat → Nat
  | 0 => 1
  | i+1 => i

theorem lower (m : Tm S) : (m.ren Nat.succ).ren Nat.pred = m := by
  rw [ren_ren]
  exact Spines.renId _

/-- Strengthening for a reduct of a shifted subject. There is no assumption
    on the removed type A or on the free variables of the assigned type. -/
theorem drop (v : Valid P .only Γ) (h : R P (A :: Γ) n T) (r : Red (m.ren Nat.succ) n) :
    R P Γ (n.ren Nat.pred) (T.ren Nat.pred) := by
  have l : Closed (A :: Γ) Nat.pred other := by
    intro i X a b
    cases a with
    | zero => cases b
    | succ k => rw [ren_ren, ren_ren]; rfl
  have k : Images P (A :: Γ) Γ Nat.pred other := by
    refine ⟨v, ?_⟩
    intro i X a b
    cases a with
    | zero => cases b
    | succ k => rw [lower]; exact v.vars k
  exact (move h l (through r (by rw [ren_ren, ren_ren]; rfl))).2 k

end FrontierResearch.Thin
