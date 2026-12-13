import FrontierResearch.ResultTail

namespace FrontierResearch.NeutralSubst
open Tm Regular SortWitness ResultTail
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B X Y T m a b : Tm S} {s t : S} {σ : Nat → Tm S}

structure Images (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) (Y : Tm S) : Prop where
  ok : Valid P .only Δ
  ready : Ready P Δ Y
  get : ∀ {i A}, Lookup Γ i A → ∃ X, Tail Y (A.sub σ) X ∧ R P Δ (σ i) X

private theorem Images.tail (e : Images P (A :: Γ) Δ σ Y) :
    Images P Γ Δ (fun i => σ (i+1)) Y where
  ok := e.ok
  ready := e.ready
  get l := by
    have g := e.get (.succ l)
    rwa [sub_ren _ Nat.succ] at g

private theorem Images.up (e : Images P Γ Δ σ Y) (h : R P Δ (A.sub σ) (sort s)) :
    Images P (A :: Γ) (A.sub σ :: Δ) (lift σ) (Y.ren Nat.succ) where
  ok := e.ok.extend h
  ready := e.ready.up h
  get l := by
    cases l with
    | zero =>
      rw [sub_ren_succ]
      exact ⟨_, .same, .start h⟩
    | succ l =>
      obtain ⟨_, p, v⟩ := e.get l
      rw [sub_ren_succ]
      exact ⟨_, p.up, .wk v h⟩

private theorem atSort (d : ∃ U, Tail Y (sort s) U ∧ R P Γ m U) :
    R P Γ m (sort s) := by
  obtain ⟨_, c, g⟩ := d
  exact .reduce rfl g c.atSort

/-- The result type may temporarily be above a common reduct. The
    exact new product is formed before reducing its assignment. -/
theorem replace (d : R P Γ m T) (e : Images P Γ Δ σ Y) :
    ∃ U, Tail Y (T.sub σ) U ∧ R P Δ (m.sub σ) U := by
  induction d generalizing Δ σ Y with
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
    obtain ⟨_, r, t, w⟩ := reform (e.up h).ready k c
    exact ⟨_, .cod t, .abs (.reduce rfl g r) (.prod h w rule)⟩
  | @app _ _ a A B _ _ i j =>
    obtain ⟨_, c, g⟩ := i e
    change Tail Y (pi (A.sub σ) (B.sub (lift σ))) _ at c
    obtain ⟨_, rfl, t⟩ := c.product e.ready.noPi
    obtain ⟨_, l, h⟩ := j e
    obtain ⟨_, x, y⟩ := l.conv.join
    rw [sub_inst]
    exact ⟨_, t.inst (a.sub σ), .app (.reduce rfl g (.pi x .refl)) (.reduce rfl h y)⟩
  | reduce _ _ r i =>
    obtain ⟨_, p, g⟩ := i e
    obtain ⟨_, q, t⟩ := p.project (r.sub _)
    exact ⟨_, q, .reduce rfl g t⟩
  | conv bad => cases bad

theorem plug (v : Ready P Γ Y) (c : Conv A Y) (d : R P (A :: Γ) b B) (h : R P Γ a Y) :
    ∃ U, Tail Y (B.inst a) U ∧ R P Γ (b.inst a) U := by
  apply replace d (σ := single a)
  refine ⟨valid h, v, ?_⟩
  intro i T l
  rw [← Tm.inst]
  cases l with
  | zero => rw [inst_ren_succ]; exact ⟨_, .endAt c, h⟩
  | succ g => rw [inst_ren_succ]; exact ⟨_, .same, (valid h).vars g⟩

theorem finish (u : ∃ U, Tail Y T U ∧ R P Γ m U) :
    ∃ Z, Red T Z ∧ R P Γ m Z := by
  obtain ⟨_, g, h⟩ := u
  obtain ⟨_, l, k⟩ := g.conv.join
  exact ⟨_, l, .reduce rfl h k⟩

/-- No product reduct, no restrictions on the syntax of the body.
    The endpoint can be an application with no normal form. -/
theorem substitute (p : NoPi X) (x : R P Γ X (sort t)) (c : Conv A X)
    (d : R P (A :: Γ) b B) (h : R P Γ a X) :
    ∃ Z, Red (B.inst a) Z ∧ R P Γ (b.inst a) Z := by
  exact finish (plug ⟨p, _, x⟩ c d h)

theorem move (p : NoPi X) (x : R P Γ X (sort t)) (c : Conv A X)
    (d : R P (A :: Γ) b B) :
    ∃ Z, Red B Z ∧ R P (X :: Γ) b Z := by
  have v : Valid P .only (X :: Γ) := (valid x).extend x
  have z : Ready P Γ X := ⟨p, _, x⟩
  have e : Images P (A :: Γ) (X :: Γ) var (X.ren Nat.succ) := by
    refine ⟨v, z.up x, ?_⟩
    intro i T l
    rw [sub_id]
    cases l with
    | zero => exact ⟨_, (Tail.endAt c).up, .start x⟩
    | succ k => exact ⟨_, .same, .wk ((valid x).vars k) x⟩
  have u := finish (replace d e)
  rwa [sub_id, sub_id] at u

end FrontierResearch.NeutralSubst
