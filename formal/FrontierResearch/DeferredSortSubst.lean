import FrontierResearch.DeferredSort

namespace FrontierResearch.DeferredSort
open Tm Regular BareResult
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {T U V X Y A B L m a b f : Tm S} {s p q : S} {n k : Nat} {σ : Nat → Tm S}

/-- Ask for the sorting only at actual formation sites. Under another
    product the function applied to the fresh variable supplies the term. -/
theorem Tail.reform (h : Tail P n Γ T U) (more : 0 < n)
    (d : R P Γ T (sort q)) (g : R P Γ m U)
    (site : ∃ L Δ p s, Γ = L :: Δ ∧ R P Δ L (sort p) ∧ P.rule p q s) :
    ∃ V, Tail P n Γ T V ∧ Red U V ∧ R P Γ V (sort q) := by
  induction h generalizing m q with
  | same => exact ⟨_, .same, .refl, d⟩
  | tip r safe =>
    obtain ⟨_, _, _, _, eq, x, j⟩ := site
    obtain ⟨_, l, w⟩ := safe.here more (valid (Subject.sound d)) eq x j d r g
    exact ⟨_, .tip (r.trans l) (safe.change (.red l)), l, w⟩
  | cod a _ i =>
    obtain ⟨_, _, x, y, j⟩ := Pair.form d
    obtain ⟨_, t, l, w⟩ := i (Nat.zero_lt_succ _) y (ContextInput.fresh x g) ⟨_, _, _, _, rfl, x, j⟩
    exact ⟨_, .cod a t, .pi .refl l, .prod x w j⟩

/-- In the whole-product case both assigned domains can change. Keep
    the codomain while joining the domains, with no sorting of the join. -/
theorem applyTail (g : R P Γ f U) (h : R P Γ a V)
    (u : Tail P n Γ (pi A B) U) (t : Tail P n Γ A V) :
    ∃ W, Tail P n Γ (B.inst a) W ∧ R P Γ (app f a) W := by
  cases u with
  | same => exact ⟨_, .same, .app (.reduce rfl g (.pi t.red .refl)) h⟩
  | cod d z =>
    have arg := Has.conv rfl (Subject.sound h) d (.symm (.red t.red))
    have w : Over (n+1) n (A :: Γ) Γ (single a) := ⟨rfl,fun _ => rfl⟩
    exact ⟨_, z.move (Barrier.one arg) w, .app (.reduce rfl g (.pi t.red .refl)) h⟩
  | tip r z =>
    obtain ⟨X, Y, rfl, l, y⟩ := r.pi_inv
    have c := (Conv.red t.red).symm.trans (.red l)
    obtain ⟨_, v, w⟩ := c.join
    rcases regular (Subject.sound g) with ⟨_, eq⟩ | ⟨_, formed⟩
    · cases eq
    obtain ⟨_, x⟩ := domain formed
    have arg := Has.conv rfl (Subject.sound h) x c
    exact ⟨_, .tip (y.sub (single a)) (z.apply arg),
      .app (.reduce rfl g (.pi w .refl)) (.reduce rfl h v)⟩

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
      rw [sub_ren_succ]
      exact ⟨_, p.up d, .wk v d⟩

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
    obtain ⟨_, t, r, y⟩ := c.reform (Nat.zero_lt_succ _) k g ⟨_, _, _, _, rfl, h, rule⟩
    exact ⟨_, .cod (Subject.sound h) t, .abs (.reduce rfl g r) (.prod h y rule)⟩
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
theorem substitute (p : Safe P 0 Γ A) (c : Conv A X)
    (d : R P (A :: Γ) b B) (h : R P Γ a X) :
    ∃ U, Red (B.inst a) U ∧ R P Γ (b.inst a) U := by
  obtain ⟨_, r, x⟩ := c.join
  exact plug (.tip r (p.change (.red r))) d (.reduce rfl h x)

/-- Retype the unchanged body under a new declaration of any R sort. -/
theorem move (p : Safe P 0 Γ A) (c : Conv A X)
    (d : R P (A :: Γ) b B) (x : R P Γ X (sort t)) :
    ∃ U, Red B U ∧ R P (X :: Γ) b U := by
  obtain ⟨_, r, w⟩ := c.join
  have v := (Tail.tip r (p.change (.red r))).up x
  have e : Images P 1 (A :: Γ) (X :: Γ) var := by
    refine ⟨(valid x).extend x, ?_⟩
    intro i T l
    rw [sub_id]
    cases l with
    | zero => exact ⟨_, v, .reduce rfl (.start x) (w.ren _)⟩
    | succ k => exact ⟨_, .same, .wk ((valid x).vars k) x⟩
  obtain ⟨_, f, k⟩ := replace d e
  rw [sub_id] at f k
  exact ⟨_, f.red, k⟩

end FrontierResearch.DeferredSort
