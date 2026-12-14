import FrontierResearch.NormalReturnShape

namespace FrontierResearch.NormalReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B T L b m n f g a c : Tm S} {s : S}
  {k l : Nat → Bool} {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat}

/-- Exact variable assignments in the translated context. -/
structure Env (P : Spec S) (Γ Δ : List (Tm S)) (k : Nat → Bool)
    (σ : Nat → Tm S) : Prop where
  valid : Valid P .only Δ
  vars : ∀ {i A}, Lookup Γ i A → R P Δ (σ i) (tr k σ A)
  heads : ∀ i, k i = true → Ready (σ i)

theorem Env.extend (v : Env P Γ Δ k σ) (d : R P Δ (tr k σ A) (sort s)) :
    Env P (A :: Γ) (tr k σ A :: Δ) (up k) (lift σ) where
  valid := v.valid.extend d
  vars h := by
    cases h with
    | zero => rw [← shift]; exact .start d
    | succ w => rw [← shift]; exact .wk (v.vars w) d
  heads := liftReady v.heads

theorem weaken (k : Nat → Bool) (σ : Nat → Tm S) (m : Tm S) :
    tr k σ (m.ren Nat.succ) = tr (fun i => k (i+1)) (fun i => σ (i+1)) m := by
  have e := rename m (k := fun i => k (i+1)) (l := k) (ρ := Nat.succ)
    (σ := fun i => σ (i+1)) (τ := σ) (ψ := id) (fun _ => rfl) (fun _ => Spines.renId _)
  rw [Spines.renId] at e
  exact e.symm

theorem Env.tail (v : Env P (A :: Γ) Δ k σ) :
    Env P Γ Δ (fun i => k (i+1)) (fun i => σ (i+1)) where
  valid := v.valid
  vars h := by
    have x := v.vars (.succ h)
    rwa [weaken] at x
  heads i := v.heads (i+1)

/-- Invert the lambda at its actual product assignment. The normal
    annotation cannot have changed, though the codomain may have. -/
theorem applyCall {p : Bool} (h : p = true → Ready f)
    (x : R P Γ f (pi A B)) (y : R P Γ a A) :
    R P Γ (call p f a) (B.inst a) := by
  cases p with
  | false => exact .app x y
  | true =>
    cases f with
    | lam L b =>
      cases h rfl with
      | stop z => exact (z rfl).elim
      | more v _ _ =>
        obtain ⟨_, _, w, d, _⟩ := Repair.generation x
        obtain ⟨_, _, e, r, t⟩ := w.pi_inv
        cases e
        cases v.frozen r
        exact .reduce rfl (instantiate d y) (t.sub (single a))
    | _ => exact .app x y

theorem typed (d : R P Γ m T) (v : Env P Γ Δ k σ) :
    R P Δ (tr k σ m) (tr k σ T) := by
  induction d generalizing Δ k σ with
  | ax h => exact v.valid.sorts h
  | start => exact v.vars .zero
  | wk _ _ i _ => rw [weaken, weaken]; exact i v.tail
  | prod _ _ r i j => exact .prod (i v) (j (v.extend (i v))) r
  | abs _ _ i j =>
    obtain ⟨_, h⟩ := domain (j v)
    exact .abs (i (v.extend h)) (j v)
  | @app Γ f a A B _ _ i j =>
    apply Has.reduce rfl _ (plug k σ B a)
    exact applyCall (p := marked k f) (ready v.heads) (i v) (j v)
  | reduce _ _ r i => exact .reduce rfl (i v) (reduce k σ r)
  | conv h => cases h

def one : Nat → Bool
  | 0 => true
  | _+1 => false

theorem plain (m : Tm S) : tr (fun _ => false) var m = m := by
  have h : up (fun _ => false) = fun _ => false := by funext i; cases i <;> rfl
  have e : lift (var : Nat → Tm S) = var := by funext i; cases i <;> rfl
  have off (f : Tm S) : marked (fun _ => false) f = false := by
    induction f with
    | app _ _ i _ => exact i
    | _ => rfl
  induction m with
  | var | sort => rfl
  | lam _ _ i j | pi _ _ i j => simp only [tr, h, e, i, j]
  | app _ _ i j => simp only [tr, off, call, i, j]

theorem beneath (a m : Tm S) : tr one (single a) (m.ren Nat.succ) = m := by
  rw [weaken]
  exact plain m

theorem singleEnv (x : R P Γ a A) (h : Ready a) :
    Env P (A :: Γ) Γ one (single a) where
  valid := valid x
  vars y := by
    cases y with
    | zero => rw [beneath]; exact x
    | succ u => rw [beneath]; exact (valid x).vars u
  heads := by
    rintro (_|i) z
    · exact h
    · cases z

end FrontierResearch.NormalReturn
