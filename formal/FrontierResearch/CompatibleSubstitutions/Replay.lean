import FrontierResearch.Pair

namespace FrontierResearch.CompatibleSubstitutions
open Tm Regular Repair
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A T m : Tm S} {s : S} {σ : Nat → Tm S} {E : Nat → Prop}

def up (E : Nat → Prop) : Nat → Prop
  | 0 => True
  | i+1 => E i

def Head (E : Nat → Prop) : Tm S → Prop
  | var i => E i
  | app f _ => Head E f
  | _ => True

theorem headRen (m : Tm S) (ρ : Nat → Nat) :
    Head E (m.ren ρ) ↔ Head (fun i => E (ρ i)) m := by
  induction m <;> simp_all [ren, Head]

/-- Check the whole derivation, including inferred product formation. -/
inductive Plan (P : Spec S) : (Nat → Prop) → List (Tm S) → Tm S → Tm S → Prop
  | ax {E s t} : P.ax s t → Plan P E [] (sort s) (sort t)
  | start {E Γ A s : _} : R P Γ A (sort s) → Plan P E (A :: Γ) (var 0) (A.ren Nat.succ)
  | wk {E : Nat → Prop} {Γ m T A s : _} : Plan P (fun i => E (i+1)) Γ m T → R P Γ A (sort s) →
      Plan P E (A :: Γ) (m.ren Nat.succ) (T.ren Nat.succ)
  | prod {E Γ A B s t u : _} : Plan P E Γ A (sort s) → Plan P (up E) (A :: Γ) B (sort t) →
      P.rule s t u → Plan P E Γ (pi A B) (sort u)
  | abs {E Γ A b B s : _} : Plan P (up E) (A :: Γ) b B → Plan P E Γ (pi A B) (sort s) →
      Head (up E) b → Plan P E Γ (lam A b) (pi A B)
  | app {E Γ f a A B : _} : Plan P E Γ f (pi A B) → Plan P E Γ a A →
      Plan P E Γ (app f a) (B.inst a)
  | reduce {E Γ m A B : _} : Plan P E Γ m A → Red A B → Plan P E Γ m B

theorem original (d : Plan P E Γ m T) : R P Γ m T := by
  induction d with
  | ax h => exact .ax h
  | start h => exact .start h
  | wk _ a i => exact .wk i a
  | prod _ _ r i j => exact .prod i j r
  | abs _ _ _ i j => exact .abs i j
  | app _ _ i j => exact .app i j
  | reduce _ r i => exact .reduce rfl i r

structure Images (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S)
    (E : Nat → Prop) : Prop where
  ok : Valid P .only Δ
  get : ∀ {i A}, Lookup Γ i A → Infer P Δ (σ i) (A.sub σ) ∧
    (E i → R P Δ (σ i) (A.sub σ))

theorem Images.tail (v : Images P (A :: Γ) Δ σ E) :
    Images P Γ Δ (fun i => σ (i+1)) (fun i => E (i+1)) where
  ok := v.ok
  get h := by
    have g := v.get (.succ h)
    rwa [sub_ren _ Nat.succ] at g

/-- Decompose each participating telescope from oldest to newest.
    Each annotation is interpreted using only the previous choices. -/
theorem consIff :
    Images P (A :: Γ) Δ σ E ↔
      Images P Γ Δ (fun i => σ (i+1)) (fun i => E (i+1)) ∧
      Infer P Δ (σ 0) (A.sub (fun i => σ (i+1))) ∧
      (E 0 → R P Δ (σ 0) (A.sub (fun i => σ (i+1)))) := by
  constructor
  · intro v
    have g := v.get .zero
    rw [sub_ren _ Nat.succ] at g
    exact ⟨v.tail, g⟩
  · rintro ⟨v, g⟩
    refine ⟨v.ok, ?_⟩
    intro i X l
    cases l with
    | zero => rw [sub_ren _ Nat.succ]; exact g
    | succ k => rw [sub_ren _ Nat.succ]; exact v.get k

theorem Images.extend (v : Images P Γ Δ σ E) (a : R P Δ (A.sub σ) (sort s)) :
    Images P (A :: Γ) (A.sub σ :: Δ) (lift σ) (up E) where
  ok := v.ok.extend a
  get h := by
    cases h with
    | zero =>
      rw [sub_ren_succ]
      exact ⟨⟨_, .refl, .start a⟩, fun _ => .start a⟩
    | succ l =>
      obtain ⟨⟨_, r, g⟩, k⟩ := v.get l
      rw [sub_ren_succ]
      exact ⟨⟨_, r.ren _, .wk g a⟩, fun e => .wk (k e) a⟩

theorem replay (d : Plan P E Γ m T) (v : Images P Γ Δ σ E) :
    Infer P Δ (m.sub σ) (T.sub σ) ∧
    (Head E m → R P Δ (m.sub σ) (T.sub σ)) := by
  induction d generalizing Δ σ with
  | ax a => exact ⟨⟨_, .refl, v.ok.sorts a⟩, fun _ => v.ok.sorts a⟩
  | start => exact v.get .zero
  | wk _ _ i =>
    rw [sub_ren _ Nat.succ, sub_ren _ Nat.succ, headRen]
    exact i v.tail
  | prod _ _ rule i j =>
    have a := exactSort (i v).1
    have b := exactSort (j (v.extend a)).1
    exact ⟨⟨_, .refl, .prod a b rule⟩, fun _ => .prod a b rule⟩
  | @abs _ _ A b B s _ _ h i j =>
    have p : R P Δ (pi (A.sub σ) (B.sub (lift σ))) (sort s) :=
      exactSort (j v).1
    obtain ⟨_, a⟩ := domain p
    have g := (i (v.extend a)).2 h
    exact ⟨⟨_, .refl, .abs g p⟩, fun _ => .abs g p⟩
  | @app _ _ f a A B _ _ i j =>
    rw [sub_inst]
    obtain ⟨⟨_, r, g⟩, k⟩ := i v
    obtain ⟨_, t, y⟩ := (j v).1
    change Red (pi _ _) _ at r
    obtain ⟨_, _, rfl, l, b⟩ := r.pi_inv
    obtain ⟨_, x, z⟩ := (Conv.trans (.symm (.red l)) (.red t)).join
    refine ⟨⟨_, b.sub (single (a.sub σ)), .app (.reduce rfl g (.pi x .refl))
      (.reduce rfl y z)⟩, fun e => ?_⟩
    exact .app (.reduce rfl (k e) (.pi t .refl)) y
  | reduce _ r i =>
    obtain ⟨⟨_, t, g⟩, k⟩ := i v
    obtain ⟨_, x, y⟩ := (Conv.trans (.symm (.red (r.sub σ))) (.red t)).join
    exact ⟨⟨_, x, .reduce rfl g y⟩, fun e => .reduce rfl (k e) (r.sub σ)⟩

/-- The two source contexts can be different. The endpoints, including
    all repeated parameters, are in one fixed target. -/
theorem glue {Ξ : List (Tm S)} {τ : Nat → Tm S} {F : Nat → Prop} {n C : Tm S}
    (d : Plan P E Γ m T) (v : Images P Γ Δ σ E) (h : Head E m)
    (k : Plan P F Ξ n (sort s)) (w : Images P Ξ Δ τ F)
    (subject : m.sub σ = C) (align : Red (T.sub σ) (n.sub τ)) :
    R P Δ C (n.sub τ) ∧ R P Δ (n.sub τ) (sort s) := by
  subst C
  exact ⟨.reduce rfl ((replay d v).2 h) align, exactSort (replay k w).1⟩

def older (i : Nat) := i ≠ 0

theorem change {X U B : Tm S} {q : S}
    (u : R P Γ U (sort q)) (c : Conv U X)
    (d : Plan P older (X :: Γ) B (sort s)) : R P (U :: Γ) B (sort s) := by
  have v : Images P (X :: Γ) (U :: Γ) var older := by
    refine ⟨valid (.start u), ?_⟩
    intro i A l
    rw [sub_id]
    cases l with
    | zero =>
      obtain ⟨_, a, b⟩ := c.join
      exact ⟨⟨_, b.ren _, .reduce rfl (.start u) (a.ren _)⟩, fun e => (e rfl).elim⟩
    | succ k =>
      have g := Has.wk ((valid u).vars k) u
      exact ⟨⟨_,.refl,g⟩, fun _ => g⟩
  have g := exactSort (replay d v).1
  rwa [sub_id] at g

/-- Neither X nor the exposed domain needs to equal the declaration U.
    No rule with the pair of input sorts is required. -/
theorem pair {X U W B L : Tm S} {p q : S}
    (w : R P Γ W (sort p)) (u : R P Γ U (sort q))
    (r : Red W (pi A B)) (c : Conv U A)
    (t : Red B L) (e : Conv U X) (d : Plan P older (X :: Γ) L (sort s)) :
    ∃ C, R P (W.ren Nat.succ :: U :: Γ) (app (var 0) (var 1)) C ∧
      R P (W.ren Nat.succ :: U :: Γ) C (sort s) := by
  obtain ⟨_, a, b⟩ := c.join
  have g := Has.wk (change u e d) (Has.wk w u)
  have f := Has.start (Has.wk w u)
  have x := Has.wk (Has.start u) (Has.wk w u)
  have y := Has.app (Has.reduce rfl f
    (((r.trans (.pi b t)).ren Nat.succ).ren Nat.succ))
    (Has.reduce rfl x ((a.ren Nat.succ).ren Nat.succ))
  refine ⟨_, ?_, g⟩
  have eq : ((L.ren (under Nat.succ)).ren (under Nat.succ)).inst (var 1) =
      L.ren Nat.succ := by
    rw [inst, sub_ren, sub_ren, ren_as_sub]
    apply congrArg (fun σ => L.sub σ)
    funext i
    cases i <;> rfl
  rw [show (var 0 : Tm S).ren Nat.succ = var 1 from rfl, eq] at y
  exact y

end FrontierResearch.CompatibleSubstitutions
