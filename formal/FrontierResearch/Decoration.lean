import FrontierResearch.Marks

namespace FrontierResearch.Decoration
open Tm Regular Uniqueness Marks
universe u
variable {S : Type u}

/-- A decoration records the chosen product at each introduction.
    Index by the assigned type, since arbitrary P need not give unique types. -/
inductive Tag (P : Spec S) : List (Tm S) → Tm S → Tm S → Raw S → Prop
  | atom {Γ i T} : D P Γ (var i) T → Tag P Γ (var i) T (var i)
  | srt {Γ s T} : D P Γ (sort s) T → Tag P Γ (sort s) T (sort (some s))
  | prod {Γ A B L E s t u} : Tag P Γ A (sort s) L → Tag P (A :: Γ) B (sort t) E →
      P.rule s t u → Tag P Γ (pi A B) (sort u) (pi L E)
  | abs {Γ A b B L c E s t u} : Tag P Γ A (sort s) L → Tag P (A :: Γ) b B c →
      Tag P (A :: Γ) B (sort t) E → P.rule s t u →
      Tag P Γ (lam A b) (pi A B) (lam L (keep c E))
  | app {Γ f a A B g d} : Tag P Γ f (pi A B) g → Tag P Γ a A d →
      Tag P Γ (app f a) (B.inst a) (app g d)
  | conv {Γ m A B x s} : Tag P Γ m A x → D P Γ B (sort s) → Conv A B → Tag P Γ m B x

variable {P : Spec S} {Γ Δ : List (Tm S)}
  {m n f a b T U A B X Y : Tm S} {s t : S} {x y z : Raw S}

theorem forget (h : Tag P Γ m T x) : D P Γ m T := by
  induction h with
  | atom d | srt d => exact d
  | prod _ _ r i j => exact .prod i j r
  | abs _ _ _ r i j k => exact .abs j (.prod i k r)
  | app _ _ i j => exact .app i j
  | conv _ d c i => exact .conv rfl i d c

private theorem prodParts (h : Tag P Γ (pi A B) T x) :
    ∃ L E s t u, x = pi L E ∧ Tag P Γ A (sort s) L ∧
      Tag P (A :: Γ) B (sort t) E ∧ P.rule s t u := by
  generalize e : pi A B = m at h
  induction h with
  | prod a b r => cases e; exact ⟨_, _, _, _, _, rfl, a, b, r⟩
  | conv _ _ _ i => exact i e
  | _ => cases e

private theorem lamParts (h : Tag P Γ (lam A b) T x) :
    ∃ B L c E s, x = lam L (keep c E) ∧ D P Γ A (sort s) ∧
      Tag P (A :: Γ) b B c ∧ Conv (pi A B) T := by
  generalize e : lam A b = m at h
  induction h with
  | abs a d _ _ => cases e; exact ⟨_, _, _, _, _, rfl, forget a, d, .red .refl⟩
  | conv _ _ k i =>
    obtain ⟨_, _, _, _, _, rfl, a, b, c⟩ := i e
    exact ⟨_, _, _, _, _, rfl, a, b, c.trans k⟩
  | _ => cases e

def sends (ρ : Nat → Nat) : Nat → Tm S := fun i => var (ρ i)

private theorem up {ρ : Nat → Nat} (w : MapTo P .ordinary Γ Δ (sends ρ)) (d : D P Γ A (sort s)) :
    MapTo P .ordinary (A :: Γ) (A.ren ρ :: Δ) (sends (under ρ)) := by
  have q : sends (S := S) (under ρ) = lift (sends ρ) := by funext i; cases i <;> rfl
  rw [q, ren_as_sub]
  exact extend w (transport d w)

private theorem moved {ρ : Nat → Nat} (w : MapTo P .ordinary Γ Δ (sends ρ)) (d : D P Γ m T) :
    D P Δ (m.ren ρ) (T.ren ρ) := by
  rw [ren_as_sub, ren_as_sub]
  exact transport d w

theorem rename (h : Tag P Γ m T x) {ρ : Nat → Nat} (w : MapTo P .ordinary Γ Δ (sends ρ)) :
    Tag P Δ (m.ren ρ) (T.ren ρ) (x.ren ρ) := by
  induction h generalizing Δ ρ with
  | atom d => exact .atom (moved w d)
  | srt d => exact .srt (moved w d)
  | prod a _ r i j => exact .prod (i w) (j (up w (forget a))) r
  | abs a _ _ r i j k =>
    have v := up w (forget a)
    exact .abs (i w) (j v) (k v) r
  | app _ _ i j => rw [ren_inst]; exact .app (i w) (j w)
  | conv _ d c i => exact .conv (i w) (moved w d) (Spines.convRen c _)

private theorem weaken (h : Tag P Γ m T x) (d : D P Γ A (sort s)) :
    Tag P (A :: Γ) (m.ren Nat.succ) (T.ren Nat.succ) (x.ren Nat.succ) := by
  apply rename h
  refine ⟨(valid d).extend d, ?_⟩
  intro i U l
  exact (ren_as_sub U Nat.succ) ▸ (show D P (A :: Γ) (var (i+1)) (U.ren Nat.succ) from
    .wk ((valid d).vars l) d)

/-- Existence uses no normalization hypothesis. -/
theorem decorate (h : D P Γ m T) : ∃ x, Tag P Γ m T x := by
  induction h with
  | ax a => exact ⟨_, .srt (.ax a)⟩
  | start h => exact ⟨_, .atom (.start h)⟩
  | wk _ d i _ =>
    obtain ⟨_, t⟩ := i
    exact ⟨_, weaken t d⟩
  | prod _ _ r i j =>
    obtain ⟨_, a⟩ := i
    obtain ⟨_, b⟩ := j
    exact ⟨_, .prod a b r⟩
  | abs _ _ i j =>
    obtain ⟨_, b⟩ := i
    obtain ⟨_, p⟩ := j
    obtain ⟨_, _, _, _, _, _, a, g, r⟩ := prodParts p
    exact ⟨_, .abs a b g r⟩
  | app _ _ i j =>
    obtain ⟨_, f⟩ := i
    obtain ⟨_, a⟩ := j
    exact ⟨_, .app f a⟩
  | conv _ _ d c i _ =>
    obtain ⟨_, g⟩ := i
    exact ⟨_, .conv g d c⟩
  | reduce bad => cases bad

private theorem typeOfVar {i} (h : D P Γ (var i) T) : ∃ s, D P Γ T (sort s) := by
  generalize e : var i = m at h
  induction h generalizing i with
  | start a => exact ⟨_, .wk a a⟩
  | @wk _ m _ _ _ _ d j _ =>
    cases m with
    | var =>
      obtain ⟨_, h⟩ := j rfl
      exact ⟨_, .wk h d⟩
    | _ => cases e
  | conv _ _ d => exact ⟨_, d⟩
  | reduce bad => cases bad
  | _ => cases e

private structure Images (P : Spec S) (Γ Δ : List (Tm S))
    (σ : Nat → Tm S) (τ : Nat → Raw S) : Prop where
  plain : MapTo P .ordinary Γ Δ σ
  tags : ∀ {i A}, Lookup Γ i A → Tag P Δ (σ i) (A.sub σ) (τ i)

variable {σ : Nat → Tm S} {τ : Nat → Raw S}

private theorem Images.up (w : Images P Γ Δ σ τ) (d : D P Γ A (sort s)) :
    Images P (A :: Γ) (A.sub σ :: Δ) (lift σ) (lift τ) where
  plain := extend w.plain (transport d w.plain)
  tags h := by
    cases h with
    | zero => rw [sub_ren_succ]; exact .atom (.start (transport d w.plain))
    | succ g => rw [sub_ren_succ]; exact weaken (w.tags g) (transport d w.plain)

private theorem substAll (h : Tag P Γ m T x) (w : Images P Γ Δ σ τ) :
    Tag P Δ (m.sub σ) (T.sub σ) (x.sub τ) := by
  induction h generalizing Δ σ τ with
  | atom d =>
    obtain ⟨_, a⟩ := typeOfVar d
    cases view d with
    | varAt l c => exact .conv (w.tags l) (transport a w.plain) (convSub c _)
  | srt d => exact .srt (transport d w.plain)
  | prod a _ r i j => exact .prod (i w) (j (w.up (forget a))) r
  | abs a _ _ r i j k =>
    have v := w.up (forget a)
    exact .abs (i w) (j v) (k v) r
  | app _ _ i j => rw [sub_inst]; exact .app (i w) (j w)
  | conv _ d c i => exact .conv (i w) (transport d w.plain) (convSub c _)

theorem substitute (h : Tag P (A :: Γ) b B x) (d : Tag P Γ a A y) :
    Tag P Γ (b.inst a) (B.inst a) (x.inst y) := by
  have v := valid (forget d)
  have tags : ∀ {i T}, Lookup (A :: Γ) i T →
      Tag P Γ (single a i) (T.sub (single a)) (single y i) := by
    intro i T l
    cases l with
    | zero => rw [← Tm.inst, inst_ren_succ]; exact d
    | succ g => rw [← Tm.inst, inst_ren_succ]; exact .atom (v.vars g)
  exact substAll h (σ := single a) (τ := single y)
    ⟨⟨v, fun g => forget (tags g)⟩, tags⟩

private theorem change (h : Tag P (A :: Γ) b B x) (a : D P Γ A (sort s))
    (r : Red A X) : Tag P (X :: Γ) b B x := by
  have d := Subject.reduction a r
  have v : MapTo P .ordinary (A :: Γ) (X :: Γ) (sends id) := by
    refine ⟨(valid d).extend d, ?_⟩
    intro i T l
    change D P _ (var i) (T.sub var)
    rw [sub_id]
    cases l with
    | zero => exact .conv rfl (.start d) (.wk a d) (.symm (.red (r.ren _)))
    | succ g => exact .wk ((valid d).vars g) d
  simpa only [Spines.renId] using rename h v

private theorem resultSort (f₀ : Tag P Γ f (pi A B) x) (a₀ : Tag P Γ a A y) :
    ∃ t, D P Γ (B.inst a) (sort t) := by
  rcases regular (forget f₀) with ⟨_, e⟩ | ⟨_, p⟩
  · cases e
  obtain ⟨_, h⟩ := codomain p
  exact ⟨_, instantiate h (forget a₀)⟩

private theorem contract (f₀ : Tag P Γ (lam A b) (pi X Y) x) (a₀ : Tag P Γ a X y) :
    ∃ z, Steps (app x y) z ∧ Tag P Γ (b.inst a) (Y.inst a) z := by
  obtain ⟨_, _, _, _, _, rfl, ha, g, c⟩ := lamParts f₀
  obtain ⟨p, q⟩ := piParts c
  obtain ⟨_, t⟩ := resultSort f₀ a₀
  have k := substitute g (.conv a₀ ha p.symm)
  exact ⟨_, .cons .beta (.cons .drop .refl), .conv k t (convSub q (single a))⟩

/-- The marked path follows an ordinary parallel step. Project only the
    marker exposed by a contracted lambda, retaining the ones inside it. -/
theorem parallel (h : Tag P Γ m T x) (r : Par m n) :
    ∃ y, Steps x y ∧ Tag P Γ n T y := by
  induction h generalizing n with
  | atom d => cases r; exact ⟨_, .refl, .atom d⟩
  | srt d => cases r; exact ⟨_, .refl, .srt d⟩
  | prod a _ ru i j =>
    cases r with
    | pi p q =>
      obtain ⟨_, u, h⟩ := i p
      obtain ⟨_, v, k⟩ := j q
      exact ⟨_, .pi u v, .prod h (change k (forget a) p.red) ru⟩
  | abs a b e ru i j _ =>
    cases r with
    | lam p q =>
      obtain ⟨_, u, h⟩ := i p
      obtain ⟨_, v, k⟩ := j q
      have d := forget a
      have t := Has.prod d (forget e) ru
      have f := Tag.abs h (change k d p.red) (change e d p.red) ru
      exact ⟨_, .lam u (.keep v .refl), .conv f t (.symm (.red (.pi p.red .refl)))⟩
  | @app Γ f a A B x y g d i j =>
    obtain ⟨_, t⟩ := resultSort g d
    cases r with
    | app p q =>
      obtain ⟨_, u, h⟩ := i p
      obtain ⟨_, v, k⟩ := j q
      exact ⟨_, .app u v, .conv (.app h k) t (.symm (.red ((Par.id B).inst q).red))⟩
    | beta p q =>
      obtain ⟨_, u, h⟩ := i (.lam (.id _) p)
      obtain ⟨_, v, k⟩ := j q
      obtain ⟨_, w, l⟩ := contract h k
      exact ⟨_, (u.app v).trans w, .conv l t (.symm (.red ((Par.id B).inst q).red))⟩
  | conv _ d c i =>
    obtain ⟨_, u, k⟩ := i r
    exact ⟨_, u, .conv k d c⟩

theorem follow (h : Tag P Γ m T x) (r : Red m n) : ∃ y, Steps x y ∧ Tag P Γ n T y := by
  refine r.preserve (Q := fun a => ∃ y, Steps x y ∧ Tag P Γ a T y) ?_ ⟨_, .refl, h⟩
  rintro a b ⟨_, p, d⟩ q
  obtain ⟨_, u, k⟩ := parallel d q
  exact ⟨_, p.trans u, k⟩

end FrontierResearch.Decoration
