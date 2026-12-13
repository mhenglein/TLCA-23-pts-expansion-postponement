import FrontierResearch.ResultFamily

namespace FrontierResearch.FamilySubst
open Tm Regular BareResult ResultFamily
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B X Y T m a b : Tm S} {s t : S} {n : Nat} {σ : Nat → Tm S}

structure Images (P : Spec S) (n : Nat) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  ok : Valid P .only Δ
  get : ∀ {i A}, Lookup Γ i A → ∃ X, Tail P n Δ (A.sub σ) X ∧ R P Δ (σ i) X

private theorem Images.tail (e : Images P n (A :: Γ) Δ σ) :
    Images P n Γ Δ (fun i => σ (i+1)) where
  ok := e.ok
  get l := by
    have g := e.get (.succ l)
    rwa [sub_ren _ Nat.succ] at g

private theorem Images.up (e : Images P n Γ Δ σ) (d : R P Δ (A.sub σ) (sort s)) :
    Images P (n+1) (A :: Γ) (A.sub σ :: Δ) (lift σ) where
  ok := e.ok.extend d
  get l := by
    cases l with
    | zero =>
      rw [sub_ren_succ]
      exact ⟨_, .same, .start d⟩
    | succ l =>
      obtain ⟨_, p, v⟩ := e.get l
      obtain ⟨_, r, q⟩ := p.up d
      rw [sub_ren_succ]
      exact ⟨_, q, .reduce rfl (.wk v d) r⟩

private theorem atSort (h : ∃ U, Tail P n Γ (sort s) U ∧ R P Γ m U) :
    R P Γ m (sort s) := by
  obtain ⟨_, t, d⟩ := h
  rwa [t.red.fromSort] at d

/-- The term is substituted exactly. Only its assigned type may need a change. -/
theorem replace (d : R P Γ m T) (e : Images P n Γ Δ σ) :
    ∃ U, Tail P n Δ (T.sub σ) U ∧ R P Δ (m.sub σ) U := by
  induction d generalizing Δ σ n with
  | ax h => exact ⟨_, .same, e.ok.sorts h⟩
  | start => exact e.get .zero
  | wk _ _ i _ => rw [sub_ren _ Nat.succ, sub_ren _ Nat.succ]; exact i e.tail
  | prod _ _ rule i j =>
    have v := atSort (i e)
    exact ⟨_, .same, .prod v (atSort (j (e.up v))) rule⟩
  | @abs _ A _ B _ _ _ i j =>
    have p : R P Δ (pi (A.sub σ) (B.sub (lift σ))) _ := atSort (j e)
    obtain ⟨_, _, h, k, rule⟩ := Pair.form p
    obtain ⟨_, c, g⟩ := i (e.up h)
    exact ⟨_, .cod (Subject.sound h) c, .abs g (.prod h (c.reform k) rule)⟩
  | app _ _ i j =>
    obtain ⟨_, c, g⟩ := i e
    obtain ⟨_, t, h⟩ := j e
    rw [sub_inst]
    exact applyTail g h c t
  | reduce _ _ r i =>
    obtain ⟨_, p, g⟩ := i e
    obtain ⟨_, q, t⟩ := p.project (r.sub _)
    exact ⟨_, q, .reduce rfl g t⟩
  | conv bad => cases bad

theorem plug (w : Tail P n Γ A X) (d : R P (A :: Γ) b B) (h : R P Γ a X) :
    ∃ U, Red (B.inst a) U ∧ R P Γ (b.inst a) U := by
  have e : Images P n (A :: Γ) Γ (single a) := by
    refine ⟨valid h, ?_⟩
    intro i T l
    rw [← Tm.inst]
    cases l with
    | zero => rw [inst_ren_succ]; exact ⟨_, w, h⟩
    | succ g => rw [inst_ren_succ]; exact ⟨_, .same, (valid h).vars g⟩
  obtain ⟨_, p, k⟩ := replace d e
  exact ⟨_, p.red, k⟩

/-- No sorting of the incoming assignment X is assumed. -/
theorem substitute (p : Stable P 0 Γ A) (c : Conv A X)
    (d : R P (A :: Γ) b B) (h : R P Γ a X) :
    ∃ U, Red (B.inst a) U ∧ R P Γ (b.inst a) U := by
  obtain ⟨_, r, q⟩ := p.here (valid (Subject.sound h))
  have x := q.down (c.symm.trans (.red r))
  exact plug (.finish r q (p.change (.red r))) d (.reduce rfl h x)

/-- Retype the unchanged body under a new declaration of any R sort. -/
theorem move (p : Stable P 0 Γ A) (c : Conv A X)
    (d : R P (A :: Γ) b B) (x : R P Γ X (sort t)) :
    ∃ U, Red B U ∧ R P (X :: Γ) b U := by
  obtain ⟨_, r, q⟩ := p.here (valid (Subject.sound x))
  have w := q.down (c.symm.trans (.red r))
  have z := Tail.finish r q (p.change (.red r))
  obtain ⟨_, u, v⟩ := z.up x
  have e : Images P 1 (A :: Γ) (X :: Γ) var := by
    refine ⟨(valid x).extend x, ?_⟩
    intro i T l
    rw [sub_id]
    cases l with
    | zero => exact ⟨_, v, .reduce rfl (.start x) ((w.ren _).trans u)⟩
    | succ k => exact ⟨_, .same, .wk ((valid x).vars k) x⟩
  obtain ⟨_, f, k⟩ := replace d e
  rw [sub_id] at f k
  exact ⟨_, f.red, k⟩

end FrontierResearch.FamilySubst
