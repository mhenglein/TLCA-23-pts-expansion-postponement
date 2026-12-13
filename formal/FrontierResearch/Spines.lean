import FrontierResearch.Functions

/- A spine lists the arguments after a head, from left to right.
   Tests use ordinary typing for the arguments and R only at the end. -/
namespace FrontierResearch.Spines
open Tm Regular Root
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {m n f a b A B X Y T U : Tm S} {s t : S} {ρ τ : Nat → Nat} {σ : Nat → Tm S}

abbrev Class (S : Type u) := List (Tm S) → Tm S → Tm S → Prop
variable {K J : Class S} {args : List (Tm S)}

def feed (m : Tm S) : List (Tm S) → Tm S
  | [] => m
  | a :: rest => feed (app m a) rest

inductive Spine (P : Spec S) (K : Class S) (Γ : List (Tm S)) :
    Tm S → List (Tm S) → Tm S → Prop
  | nil {T U : Tm S} : Conv T U → Spine P K Γ T [] U
  | cons {T a A B U : Tm S} {rest : List (Tm S)} {s : S} : Conv T (pi A B) →
      D P Γ (pi A B) (sort s) → D P Γ a A → K Γ a A →
      Spine P K Γ (B.inst a) rest U → Spine P K Γ T (a :: rest) U

def Test (P : Spec S) (K : Class S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∀ ⦃args U⦄, Spine P K Γ T args U → Handles P Γ (feed m args) U

/-- This includes weakening and is closed under composition. -/
structure Future (P : Spec S) (Γ Δ : List (Tm S)) (ρ : Nat → Nat) : Prop where
  valid : Valid P .only Δ
  ordinary : ∀ {m T}, D P Γ m T → D P Δ (m.ren ρ) (T.ren ρ)
  only : ∀ {m T}, R P Γ m T → R P Δ (m.ren ρ) (T.ren ρ)

def Safe (P : Spec S) (K : Class S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∀ ⦃Δ ρ⦄, Future P Γ Δ ρ → Test P K Δ (m.ren ρ) (T.ren ρ)

/-- Reflection is needed for substitution, admission for application. -/
structure Model (P : Spec S) (K : Class S) : Prop where
  reflect : ∀ {Γ m T}, K Γ m T → Safe P K Γ m T
  accept : ∀ {Γ m T s}, D P Γ m T → D P Γ T (sort s) → Safe P K Γ m T → K Γ m T

theorem Spine.mono (le : ∀ {Γ m T}, K Γ m T → J Γ m T) (h : Spine P K Γ T args U) :
    Spine P J Γ T args U := by
  induction h with
  | nil c => exact .nil c
  | cons c p d g _ i => exact .cons c p d (le g) i

theorem Spine.change (c : Conv X T) (h : Spine P K Γ T args U) :
    Spine P K Γ X args U := by
  cases h with
  | nil q => exact .nil (.trans c q)
  | cons q u d g p => exact .cons (.trans c q) u d g p

theorem Test.empty (g : Test P K Γ m T) : Handles P Γ m T :=
  g (.nil (.red .refl))

theorem Test.change (g : Test P K Γ m T) (c : Conv T U) : Test P K Γ m U :=
  by intro args V p; exact g (p.change c)

theorem convRen (c : Conv T U) (ρ : Nat → Nat) : Conv (T.ren ρ) (U.ren ρ) := by
  rw [ren_as_sub, ren_as_sub]; exact convSub c _

theorem Safe.change (g : Safe P K Γ m T) (c : Conv T U) : Safe P K Γ m U :=
  by intro Δ ρ w; exact (g w).change (convRen c _)

theorem renId (m : Tm S) : m.ren id = m := by rw [ren_as_sub]; exact sub_id m

theorem Safe.here (g : Safe P K Γ m T) (v : Valid P .only Γ) : Test P K Γ m T := by
  have w : Future P Γ Γ id := ⟨v, by simp only [renId]; exact fun h => h,
    by simp only [renId]; exact fun h => h⟩
  simpa only [renId] using g w

theorem Safe.move (g : Safe P K Γ m T) (w : Future P Γ Δ ρ) :
    Safe P K Δ (m.ren ρ) (T.ren ρ) := by
  intro Ξ τ v
  rw [ren_ren, ren_ren]
  exact g ⟨v.valid, fun h => by simpa only [ren_ren] using v.ordinary (w.ordinary h),
    fun h => by simpa only [ren_ren] using v.only (w.only h)⟩

private theorem changeH (h : Handles P Γ m T) (c : Conv T U) : Handles P Γ m U := by
  intro n r
  obtain ⟨v, w, p, q, g⟩ := h r
  obtain ⟨_, l, k⟩ := Conv.join (.trans c.symm (.red q))
  exact ⟨_, _, p, l, .reduce rfl g k⟩

private theorem expandH (h : Handles P Γ n T) (r : Red m n) : Handles P Γ m T := by
  intro x p
  obtain ⟨_, a, b⟩ := Conv.join (.trans (.symm (.red r)) (.red p))
  obtain ⟨_, _, q, k, g⟩ := h a
  exact ⟨_, _, b.trans q, k, g⟩

private theorem feedRed (r : Red m n) (args : List (Tm S)) : Red (feed m args) (feed n args) := by
  induction args generalizing m n with
  | nil => exact r
  | cons a rest i => exact i (.app r .refl)

private def Stuck (m : Tm S) := ∀ {A b}, Red m (lam A b) → False

private theorem neutralStep (h : Stuck f) (g : Handles P Γ f (pi A B))
    (d : Handles P Γ a A) : Stuck (app f a) ∧ Handles P Γ (app f a) (B.inst a) := by
  constructor
  · intro L b p
    obtain ⟨_, _, q, _, e | ⟨_, _, rfl, _⟩⟩ := fromApp p
    · cases e
    · exact h q
  intro U r
  obtain ⟨x, y, q, p, e | ⟨_, _, rfl, _⟩⟩ := fromApp r
  · subst U
    obtain ⟨_, _, l, k, hg⟩ := g q
    obtain ⟨_, _, t, u, hd⟩ := d p
    obtain ⟨_, _, rfl, ax, by'⟩ := k.pi_inv
    obtain ⟨_, rx, ry⟩ := Conv.join (.trans (.symm (.red ax)) (.red u))
    exact ⟨_, _, .app l t, .trans (by'.sub (single _)) (arg _ (p.trans t)),
      .app (.reduce rfl hg (.pi rx .refl)) (.reduce rfl hd ry)⟩
  · exact (h q).elim

private theorem neutral (model : Model P K) (v : Valid P .only Γ)
    (k : Stuck m) (h : Handles P Γ m T) : Test P K Γ m T := by
  intro args U path
  induction path generalizing m with
  | nil c => exact changeH h c
  | cons c _ _ ka _ i =>
    obtain ⟨r, p⟩ := neutralStep k (changeH h c) ((model.reflect ka).here v).empty
    exact i r p

private theorem variableSafe (model : Model P K) {i : Nat} (h : R P Γ (var i) T) :
    Safe P K Γ (var i) T := by
  intro Δ ρ w
  have v : ∀ {u}, Red (var (ρ i) : Tm S) u → u = var (ρ i) := by
    intro u r
    generalize e : (var (ρ i) : Tm S) = x at r
    rw [← e]
    induction r with
    | refl => exact e.symm
    | trans _ _ j k => exact k (j e).symm
    | _ => cases e
  apply neutral model w.valid
  · intro L b q; cases v q
  intro U r
  cases v r
  exact ⟨_, _, .refl, .refl, w.only h⟩

private structure Env (P : Spec S) (K : Class S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  ok : Valid P .only Δ
  vars : ∀ {i A}, Lookup Γ i A → D P Δ (σ i) (A.sub σ) ∧ Safe P K Δ (σ i) (A.sub σ)

private theorem Env.map (e : Env P K Γ Δ σ) : MapTo P .ordinary Γ Δ σ where
  valid := ⟨fun h => Subject.sound (e.ok.sorts h), fun h => Subject.sound (e.ok.vars h)⟩
  vars h := (e.vars h).1

private theorem Env.move (e : Env P K Γ Δ σ) (w : Future P Δ Ξ ρ) :
    Env P K Γ Ξ (fun i => (σ i).ren ρ) where
  ok := w.valid
  vars h := by
    rw [← ren_sub]
    exact ⟨w.ordinary (e.vars h).1, (e.vars h).2.move w⟩

private theorem Env.tail (e : Env P K (A :: Γ) Δ σ) : Env P K Γ Δ (fun i => σ (i+1)) where
  ok := e.ok
  vars h := by
    have p := e.vars (.succ h)
    rwa [sub_ren] at p

private theorem Env.up (model : Model P K) (e : Env P K Γ Δ σ)
    (ha : D P Γ A (sort s)) (r : Red (A.sub σ) X) (hx : R P Δ X (sort s)) :
    Env P K (A :: Γ) (X :: Δ) (lift σ) where
  ok := e.ok.extend hx
  vars h := by
    have w : Future P Δ (X :: Δ) Nat.succ :=
      ⟨e.ok.extend hx, fun g => .wk g (Subject.sound hx), fun g => .wk g hx⟩
    cases h with
    | zero =>
      rw [sub_ren_succ]
      have c := Conv.symm (Conv.red (r.ren Nat.succ))
      exact ⟨.conv rfl (.start (Subject.sound hx)) (w.ordinary (transport ha e.map)) c,
        (variableSafe model (.start hx)).change c⟩
    | succ l =>
      rw [sub_ren_succ]
      exact ⟨w.ordinary (e.vars l).1, (e.vars l).2.move w⟩

private def plug (σ : Nat → Tm S) (a : Tm S) := fun i => (lift σ i).inst a

private theorem plugSub (b a : Tm S) (σ : Nat → Tm S) :
    b.sub (plug σ a) = (b.sub (lift σ)).inst a := by
  rw [inst, sub_sub]; rfl

private theorem Env.plugging (e : Env P K Γ Δ σ) (d : D P Δ a (A.sub σ))
    (g : Safe P K Δ a (A.sub σ)) : Env P K (A :: Γ) Δ (plug σ a) where
  ok := e.ok
  vars h := by
    cases h with
    | zero =>
      rw [plugSub, sub_ren_succ, inst_ren_succ]
      exact ⟨d, g⟩
    | succ l =>
      rw [plugSub, sub_ren_succ, inst_ren_succ]
      simp only [plug, lift, inst_ren_succ]
      exact e.vars l

private def Good (P : Spec S) (K : Class S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∀ ⦃Δ σ⦄, Env P K Γ Δ σ → Test P K Δ (m.sub σ) (T.sub σ)

private theorem Good.safe (g : Good P K Γ m T) (e : Env P K Γ Δ σ) :
    Safe P K Δ (m.sub σ) (T.sub σ) := by
  intro Ξ ρ w
  rw [ren_sub, ren_sub]
  exact g (e.move w)

private theorem atSort (g : Good P K Γ m (sort s)) (e : Env P K Γ Δ σ)
    (r : Red (m.sub σ) U) : ∃ V, Red U V ∧ R P Δ V (sort s) := by
  obtain ⟨_, _, p, q, h⟩ := (g e).empty r
  change Red (sort s) _ at q
  rw [q.fromSort] at h
  exact ⟨_, p, h⟩

private theorem sortTest (g : Handles P Γ m (sort s)) : Test P K Γ m (sort s) := by
  intro args U path
  cases path with
  | nil c => exact changeH g c
  | cons c =>
    obtain ⟨_, p, q⟩ := c.join
    obtain ⟨_, _, rfl, _⟩ := q.pi_inv
    cases p.fromSort

private theorem product {u : S} (model : Model P K) (d : D P Γ A (sort s))
    (ga : Good P K Γ A (sort s)) (gb : Good P K (A :: Γ) B (sort t)) (rule : P.rule s t u) :
    Good P K Γ (pi A B) (sort u) := by
  intro Δ σ e
  apply sortTest
  intro U r
  obtain ⟨_, _, rfl, ra, rb⟩ := Red.pi_inv (A := A.sub σ) (B := B.sub (lift σ)) r
  obtain ⟨_, p, ha⟩ := atSort ga e ra
  obtain ⟨_, q, hb⟩ := atSort gb (e.up model d (ra.trans p) ha) rb
  exact ⟨_, _, .pi p q, .refl, .prod ha hb rule⟩

private theorem components (c : Conv (pi A B) (pi X Y)) : Conv A X ∧ Conv B Y := by
  obtain ⟨_, p, q⟩ := c.join
  obtain ⟨_, _, rfl, a, b⟩ := p.pi_inv
  obtain ⟨_, _, e, x, y⟩ := q.pi_inv
  cases e
  exact ⟨.trans (.red a) (.symm (.red x)), .trans (.red b) (.symm (.red y))⟩

/-- A nonempty spine makes the body induction available at an actual
    substitution. For the empty spine keep the two product inductions. -/
private theorem abstraction {u : S} (model : Model P K) (d : D P Γ A (sort s))
    (ga : Good P K Γ A (sort s)) (gB : Good P K (A :: Γ) B (sort t))
    (rule : P.rule s t u) (gb : Good P K (A :: Γ) b B) :
    Good P K Γ (lam A b) (pi A B) := by
  intro Δ σ e args U path
  cases path with
  | nil c =>
    refine changeH ?_ c
    intro W r
    obtain ⟨_, _, rfl, ra, rb⟩ := fromLam (A := A.sub σ) (b := b.sub (lift σ)) r
    obtain ⟨_, p, ha⟩ := atSort ga e ra
    have ex := e.up model d (ra.trans p) ha
    obtain ⟨_, _, q, bw, hb⟩ := (gb ex).empty rb
    obtain ⟨_, wz, hz⟩ := atSort gB ex bw
    exact ⟨_, _, .lam p q, .pi (ra.trans p) (bw.trans wz),
      .abs (.reduce rfl hb wz) (.prod ha hz rule)⟩
  | cons c _ da ka tail =>
    obtain ⟨dx, dy⟩ := components (A := A.sub σ) (B := B.sub (lift σ)) c
    have ha : D P Δ _ (A.sub σ) := .conv rfl da (transport d e.map) dx.symm
    have body := gb (e.plugging ha ((model.reflect ka).change dx.symm))
    rw [plugSub, plugSub] at body
    intro u r
    exact expandH (body (tail.change (convSub dy (single _)))) (feedRed .beta _) r

private theorem Good.app (model : Model P K) (df : D P Γ f (pi A B))
    (da : D P Γ a A) (gf : Good P K Γ f (pi A B)) (ga : Good P K Γ a A) :
    Good P K Γ (Tm.app f a) (B.inst a) := by
  rcases regular df with ⟨_, e⟩ | ⟨_, dp⟩
  · cases e
  obtain ⟨_, d⟩ := domain dp
  intro Δ σ e
  rw [sub_inst]
  intro args U path
  have k := model.accept (transport da e.map) (transport d e.map) (ga.safe e)
  intro V r
  exact gf e (.cons (.red .refl) (transport dp e.map) (transport da e.map) k path) r

private def Emb (Γ Δ : List (Tm S)) (ρ : Nat → Nat) :=
  ∀ {i T}, Lookup Γ i T → Lookup Δ (ρ i) (T.ren ρ)

private theorem underEmb (e : Emb Γ Δ ρ) : Emb (A :: Γ) (A.ren ρ :: Δ) (under ρ) := by
  have shift (m : Tm S) : (m.ren Nat.succ).ren (under ρ) = (m.ren ρ).ren Nat.succ := by
    rw [ren_ren, ren_ren]; rfl
  intro i T h
  cases h with
  | zero => rw [shift]; exact .zero
  | succ k => rw [shift]; exact .succ (e k)

private theorem move (g : Good P K Γ m T) (h : Emb Γ Δ ρ) :
    Good P K Δ (m.ren ρ) (T.ren ρ) := by
  intro Ξ σ e
  rw [sub_ren, sub_ren]
  refine g ⟨e.ok, ?_⟩
  intro i X l
  have k := e.vars (h l)
  rwa [sub_ren] at k

private def Parts (P : Spec S) (K : Class S) (Γ : List (Tm S)) (m : Tm S) :=
  ∀ {A B}, m = pi A B → ∃ s t u, P.rule s t u ∧ D P Γ A (sort s) ∧
    Good P K Γ A (sort s) ∧ Good P K (A :: Γ) B (sort t)

private theorem partsWk (p : Parts P K Γ m) (hx : R P Γ X (sort s)) :
    Parts P K (X :: Γ) (m.ren Nat.succ) := by
  intro A B e
  cases m with
  | pi A B =>
    change pi _ _ = _ at e
    cases e
    obtain ⟨s,t,u,r,d,i,j⟩ := p rfl
    have w : Emb Γ (X :: Γ) Nat.succ := fun h => .succ h
    exact ⟨s,t,u,r,.wk d (Subject.sound hx),move i w,move j (underEmb w)⟩
  | _ => cases e

private theorem fundamental (model : Model P K) (h : R P Γ m T) :
    Good P K Γ m T ∧ Parts P K Γ m := by
  induction h with
  | ax ax =>
    refine ⟨?_, fun e => by cases e⟩
    intro Δ σ e
    apply sortTest
    intro U r
    cases r.fromSort
    exact ⟨_, _, .refl, .refl, e.ok.sorts ax⟩
  | start =>
    refine ⟨?_, fun e => by cases e⟩
    intro Δ σ e; exact (e.vars .zero).2.here e.ok
  | wk _ hx i _ =>
    refine ⟨?_, partsWk i.2 hx⟩
    intro Δ σ e
    rw [sub_ren, sub_ren]; exact i.1 e.tail
  | prod da _ r i j =>
    refine ⟨product model (Subject.sound da) i.1 j.1 r, ?_⟩
    intro A B e; cases e
    exact ⟨_, _, _, r, Subject.sound da, i.1, j.1⟩
  | abs _ _ i j =>
    obtain ⟨_, _, _, r, d, ga, gB⟩ := j.2 rfl
    exact ⟨abstraction model d ga gB r i.1, fun e => by cases e⟩
  | app df da i j =>
    exact ⟨Good.app model (Subject.sound df) (Subject.sound da) i.1 j.1, fun e => by cases e⟩
  | conv bad => cases bad
  | reduce _ _ r i =>
    refine ⟨?_, i.2⟩
    intro Δ σ e
    exact (i.1 e).change (.red (r.sub σ))

theorem tested (model : Model P K) (h : R P Γ m T) : Safe P K Γ m T := by
  have e : Env P K Γ Γ var := by
    refine ⟨valid h, ?_⟩
    intro i X k
    rw [sub_id]
    exact ⟨Subject.sound ((valid h).vars k), variableSafe model ((valid h).vars k)⟩
  simpa only [sub_id] using (fundamental model h).1.safe e

theorem sufficient (model : Model P K) : EP P := by
  apply (Functions.criterion P).mpr
  intro Γ L b B X c s U hb _ hd r
  have g := instantiate hb hd
  exact ((tested model g).here (valid g)).empty r

/-- If EP holds, ordinary typing itself supplies such a class. -/
theorem necessary (ep : EP P) : Model P (D P) where
  reflect := by
    intro Γ m T hm Δ ρ w args U p
    have d := w.ordinary hm
    generalize m.ren ρ = f at d ⊢
    generalize T.ren ρ = A at d p
    induction p generalizing f with
    | nil c =>
      change Handles P Δ f _
      refine changeH ?_ c
      intro V r
      obtain ⟨_, q, g⟩ := Repair.drop (ep _ _ _ (Subject.reduction d r))
      exact ⟨_, _, .refl, q, g⟩
    | cons c dp da _ _ i =>
      intro v r
      exact i (f := app f _) (.app (.conv rfl d dp c) da) r
  accept h _ _ := h

theorem criterion (P : Spec S) : EP P ↔ ∃ K, Model P K :=
  ⟨fun h => ⟨_, necessary h⟩, by rintro ⟨_, m⟩; exact sufficient m⟩

end FrontierResearch.Spines
