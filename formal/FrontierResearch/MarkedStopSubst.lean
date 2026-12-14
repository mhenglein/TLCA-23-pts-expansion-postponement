import FrontierResearch.MarkedStopTail

namespace FrontierResearch.MarkedStop
open Tm Regular BareResult Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {T U V W X Y A B L m a b f Z : Tm S} {s t e p q : S}
  {n k i : Nat} {C : Tm S} {σ : Nat → Tm S}

/-- A call at the changed product exposes exactly the marked stop.
    Other binders keep their own domain, which need not be a sort. -/
theorem applyTail (g : R P Γ f U) (h : R P Γ a V)
    (u : Tail P n Γ (pi A B) U) (t : Tail P n Γ A V) :
    ∃ W, Tail P n Γ (B.inst a) W ∧ R P Γ (app f a) W := by
  have notStop : ∀ i y, U = app (var i) y → False := by
    intro i y e
    obtain ⟨_,_,rfl,_⟩ := u.red.pi_inv
    cases e
  generalize eq : pi A B = m at u
  cases u with
  | same => cases eq; exact ⟨_, .same, .app (.reduce rfl g (.pi t.red .refl)) h⟩
  | cod d z =>
    cases eq
    have arg := Has.conv rfl (Subject.sound h) d (.symm (.red t.red))
    exact ⟨_, z.move (Barrier.one arg) (Keeps.plug n a),
      .app (.reduce rfl g (.pi t.red .refl)) h⟩
  | stop => exact (notStop _ _ rfl).elim
  | @family _ _ _ i C l b r =>
    cases eq
    obtain ⟨_,_,z,p,q⟩ := r.pi_inv
    cases z
    have x := b.here.1.down ((Conv.red t.red).symm.trans (.red p))
    have y := Has.reduce rfl h x
    exact ⟨_,.stop l b q (Subject.sound y),.app (B := mark i) g y⟩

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
    have y := Tail.sort c k
    exact ⟨_, .cod (Subject.sound h) c, .abs g (.prod h y rule)⟩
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

/-- Substitution at an arbitrary expansion of Πz:C.h z. There is no
    normalization, linearity or R sorting assumption on the new type. -/
theorem substitute (g : End P C) (p : Red A (family C i)) (c : Conv A X)
    (d : R P (A :: Γ) b B) (h : R P Γ a X) :
    ∃ U, Red (B.inst a) U ∧ R P Γ (b.inst a) U := by
  have x := (bare g.ready.here.1 i).down (c.symm.trans (.red p))
  exact plug (.family (Nat.zero_le i) g.ready p) d (.reduce rfl h x)

/-- Retype the unchanged body under a new declaration of any R sort. -/
theorem move (g : End P C) (p : Red A (family C i)) (c : Conv A X)
    (d : R P (A :: Γ) b B) (x : R P Γ X (sort t)) :
    ∃ U, Red B U ∧ R P (X :: Γ) b U := by
  have w := (bare g.ready.here.1 i).down (c.symm.trans (.red p))
  have v := (Tail.family (n := 0) (Nat.zero_le i) g.ready p).up x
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

private theorem never (c : Conv (app (var i) a) (pi A B)) : False := by
  obtain ⟨_,l,r⟩ := c.join
  obtain ⟨_,rfl,_⟩ := ContextForce.spine l
  obtain ⟨_,_,eq,_⟩ := r.pi_inv
  cases eq

private theorem atProduct (b : Bare C) (l : ListAt P Δ (family C i) U) (q : Red U (pi A B)) :
    ∃ V, Red U V ∧ Bare V := by
  cases l with
  | nil c => exact ⟨_,(bare b i).down c.symm,bare b i⟩
  | @arg _ _ X Y m c _ t =>
    have x := convSub (piParts c).2 (single m)
    have j : Conv (app (var i) m) (Y.inst m) := x
    cases t.change j with
    | nil z => exact (never (z.trans (.red q))).elim
    | arg z => exact (never z).elim

/-- The product-only condition of Q041 holds independently of the
    hypothesis about alternative assignments at C. -/
theorem products (b : Bare C) (p : Red A (family C i)) :
    DeferredSort.ProductsOnly P Γ A := by
  intro Δ σ _ keeps U X Y l t
  have a := l.change (.symm (.red (p.sub σ)))
  obtain ⟨j,_,u⟩ := keeps i (Nat.zero_le _)
  simp only [family,mark,Tm.sub,lift,u,Tm.ren] at a
  have w : Bare (C.sub σ) := by
    obtain ⟨ρ,rfl⟩ := keepsVars keeps
    rw [← ren_as_sub]
    exact b.rename _
  exact atProduct (i := j) w a t

end FrontierResearch.MarkedStop
