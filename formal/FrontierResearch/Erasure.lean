import FrontierResearch.Probe

namespace FrontierResearch.Erasure
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {A B a b c d f m T U X Y : Tm S}
  {s t u : S}

/-- Paths indexed by the actual context. The only substitution law concerns
    a typed source and a typed replacement for the newest variable. -/
structure Paths (P : Spec S) where
  rel : List (Tm S) → Tm S → Tm S → Prop
  refl : ∀ {Γ a}, rel Γ a a
  trans : ∀ {Γ a b c}, rel Γ a b → rel Γ b c → rel Γ a c
  app : ∀ {Γ a b c d}, rel Γ a b → rel Γ c d → rel Γ (.app a c) (.app b d)
  lam : ∀ {Γ a b c d}, rel Γ a b → rel (a :: Γ) c d → rel Γ (.lam a c) (.lam b d)
  pi : ∀ {Γ a b c d}, rel Γ a b → rel (a :: Γ) c d → rel Γ (.pi a c) (.pi b d)
  inst : ∀ {Γ A a b T m}, D P (A :: Γ) a T → D P Γ m A →
    rel (A :: Γ) a b → rel Γ (a.inst m) (b.inst m)
  red : ∀ {Γ a b}, rel Γ a b → Red a b
  project : ∀ {Γ a b c}, rel Γ a b → Red a c → ∃ d, rel Γ c d ∧ Red b d

variable {J : Paths P}

def Follows (J : Paths P) (Γ : List (Tm S)) (m n : Tm S) :=
  ∃ t, J.rel Γ m t ∧ Red n t

def Cofinal (J : Paths P) : Prop :=
  ∀ {Γ m T n}, D P Γ m T → Red m n → Follows J Γ m n

private theorem fresh (r : Red (m.ren Nat.succ) (app f (var 0))) : False := by
  obtain ⟨q, e⟩ := r.preserve (Q := fun t => ∃ w, t = w.ren Nat.succ)
    (fun h p => by
      obtain ⟨w, rfl⟩ := h
      obtain ⟨_, _, k⟩ := Subject.pull w _ p
      exact ⟨_, k⟩) ⟨m, rfl⟩
  cases q with
  | app _ w => cases w <;> cases e
  | _ => cases e

/-- If a direct call becomes a lambda, its root contracted somewhere. -/
private theorem rootLam (h : Red (app (lam A b) a) (lam X c)) :
    Red (b.inst a) (lam X c) := by
  let Q := fun n => Red (b.inst a) n ∨
    ∃ L y z, n = app (lam L y) z ∧ Red b y ∧ Red a z
  have k : Q (lam X c) := by
    apply h.preserve
    · intro x y g p
      rcases g with r | ⟨_, _, _, rfl, q, u⟩
      · exact .inl (r.trans p.red)
      cases p with
      | app l z =>
        cases l with
        | lam _ f => exact .inr ⟨_, _, _, rfl, q.trans f.red, u.trans z.red⟩
      | beta l z =>
        exact .inl (((q.trans l.red).sub (single a)).trans (Root.arg _ (u.trans z.red)))
    · exact .inr ⟨_, _, _, rfl, .refl, .refl⟩
  rcases k with r | ⟨_, _, _, e, _⟩
  · exact r
  · cases e

/-- If the last argument disappears, the result lies below the indicated
    erasure. There is no requirement on the order of the earlier steps. -/
private theorem erase (run : ∀ {X c}, Red f (lam X c) → Red U (c.inst (var 0)))
    (old : Red (m.ren Nat.succ) T) (r : Red (app f (var 0)) T) : Red U T := by
  let Q := fun n => Red U n ∨ ∃ g, n = app g (var 0) ∧ Red f g
  have k : Q T := by
    apply r.preserve
    · intro x y h p
      rcases h with r | ⟨_, rfl, q⟩
      · exact .inl (r.trans p.red)
      cases p with
      | app l z =>
        cases z
        exact .inr ⟨_, rfl, q.trans l.red⟩
      | beta l z =>
        cases z
        exact .inl (run (q.trans (.lam .refl l.red)))
    · exact .inr ⟨_, rfl, .refl⟩
  rcases k with r | ⟨_, rfl, _⟩
  · exact r
  · exact (fresh old).elim

/-- Information about ordinary subterms, even after conversion or weakening. -/
private def Parts (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) : Prop :=
  match m with
  | .app f a => ∃ X Y, D P Γ f (pi X Y) ∧ D P Γ a X ∧ Conv (Y.inst a) T
  | .lam A b => ∃ B u, D P (A :: Γ) b B ∧ D P Γ (pi A B) (sort u) ∧ Conv (pi A B) T
  | .pi A B => ∃ s t u, D P Γ A (sort s) ∧ D P (A :: Γ) B (sort t) ∧ P.rule s t u ∧ Conv (sort u) T
  | _ => True

private theorem parts (h : D P Γ m T) : Parts P Γ m T := by
  induction h with
  | ax | start => trivial
  | app g h => exact ⟨_, _, g, h, .red .refl⟩
  | abs g h => exact ⟨_, _, g, h, .red .refl⟩
  | prod g h l => exact ⟨_, _, _, g, h, l, .red .refl⟩
  | @conv _ m _ _ _ _ _ _ r i _ =>
    cases m with
    | lam | app =>
      obtain ⟨_, _, d, q, p⟩ := i
      exact ⟨_, _, d, q, .trans p r⟩
    | pi =>
      obtain ⟨_, _, _, d, q, h, p⟩ := i
      exact ⟨_, _, _, d, q, h, .trans p r⟩
    | _ => exact i
  | @wk _ m _ _ _ _ hx i _ =>
    cases m with
    | app =>
      obtain ⟨_, _, d, g, p⟩ := i
      obtain ⟨_, l, r⟩ := p.join
      have c := l.ren Nat.succ
      rw [ren_inst] at c
      exact ⟨_, _, .wk d hx, .wk g hx, .trans (.red c) (.symm (.red (r.ren _)))⟩
    | lam =>
      obtain ⟨_, _, d, q, p⟩ := i
      obtain ⟨_, l, r⟩ := p.join
      exact ⟨_, _, below d hx, .wk q hx, .trans (.red (l.ren _)) (.symm (.red (r.ren _)))⟩
    | pi =>
      obtain ⟨_, _, _, d, g, r, p⟩ := i
      obtain ⟨_, l, q⟩ := p.join
      exact ⟨_, _, _, .wk d hx, below g hx, r, .trans (.red (l.ren _)) (.symm (.red (q.ren _)))⟩
    | _ => trivial
  | reduce bad => cases bad

/-- At the original annotation the argument has an ordinary typing, even
    when the assigned domain has changed. -/
theorem original (g : D P Γ (app (lam A b) a) T) :
    ∃ B s t u, D P Γ A (sort s) ∧ D P (A :: Γ) B (sort t) ∧ P.rule s t u ∧
      D P (A :: Γ) b B ∧ D P Γ a A := by
  obtain ⟨_, _, f, d, _⟩ := parts g
  obtain ⟨_, _, h, q, c⟩ := parts f
  obtain ⟨_, _, _, k, l, rule, _⟩ := parts q
  obtain ⟨_, p, r⟩ := c.join
  obtain ⟨_, _, rfl, xa, _⟩ := p.pi_inv
  obtain ⟨_, _, e, dx, _⟩ := r.pi_inv
  cases e
  exact ⟨_, _, _, _, k, l, rule, h, .conv rfl d k (.trans (.red dx) (.symm (.red xa)))⟩

def Heads (J : Paths P) : Prop :=
  ∀ {Γ A b a T}, D P Γ (app (lam A b) a) T → Follows J Γ (app (lam A b) a) (b.inst a)

theorem force (h : Heads J) : Cofinal J := by
  intro Γ m T n g r
  induction r generalizing Γ T with
  | refl => exact ⟨_, J.refl, .refl⟩
  | trans r _ i j =>
    obtain ⟨_, p, l⟩ := i g
    obtain ⟨_, q, k⟩ := j (Subject.reduction g r)
    obtain ⟨_, v, u⟩ := J.project q l
    exact ⟨_, J.trans p v, k.trans u⟩
  | beta => exact h g
  | app _ _ i j =>
    obtain ⟨_, _, a, b, _⟩ := parts g
    obtain ⟨_, p, l⟩ := i a
    obtain ⟨_, q, k⟩ := j b
    exact ⟨_, J.app p q, .app l k⟩
  | lam _ _ i j =>
    obtain ⟨_, _, b, hp, _⟩ := parts g
    obtain ⟨_, a⟩ := domain hp
    obtain ⟨_, p, l⟩ := i a
    obtain ⟨_, q, k⟩ := j b
    exact ⟨_, J.lam p q, .lam l k⟩
  | pi _ _ i j =>
    obtain ⟨_, _, _, a, b, _⟩ := parts g
    obtain ⟨_, p, l⟩ := i a
    obtain ⟨_, q, k⟩ := j b
    exact ⟨_, J.pi p q, .pi l k⟩

private theorem Follows.inst (h : Follows J (A :: Γ) m b)
    (g : D P (A :: Γ) m T) (d : D P Γ a A) :
    Follows J Γ (m.inst a) (b.inst a) := by
  obtain ⟨_, p, r⟩ := h
  exact ⟨_, J.inst g d p, r.sub (single _)⟩

/-- Project onto the old call in Γ,z:A. The fresh variable cannot occur
    in a reduct of the old call. Substitute a for z only after this check. -/
private theorem discharge (hs : D P Γ A (sort s)) (d : D P Γ a A) (g : D P Γ m T)
    (h : Follows J (A :: Γ) X (app f (var 0))) (r : Red X (m.ren Nat.succ))
    (run : ∀ {Y c}, Red f (lam Y c) → Red (U.ren Nat.succ) (c.inst (var 0))) :
    Follows J Γ m U := by
  obtain ⟨_, p, q⟩ := h
  obtain ⟨_, j, k⟩ := J.project p r
  have out := erase run (J.red j) (q.trans k)
  have step := Follows.inst (J := J) ⟨_, j, out⟩ (.wk g hs) d
  rwa [inst_ren_succ, inst_ren_succ] at step

/-- Under x:A introduce y:A, leaving y unused. -/
def pad (A b : Tm S) := lam (A.ren Nat.succ) (b.ren Nat.succ)

/-- The call (λx:A.(λy:A.b) z) a in Γ,z:A. -/
def padded (A b a : Tm S) :=
  app (lam (A.ren Nat.succ) (app (pad (A.ren Nat.succ) (b.ren (under Nat.succ))) (var 1)))
    (a.ren Nat.succ)

def afterPad (A b a : Tm S) :=
  app (lam (A.ren Nat.succ) (((b.inst a).ren Nat.succ).ren Nat.succ)) (var 0)

private theorem padInst (A b a : Tm S) :
    (pad A b).inst a = lam A ((b.inst a).ren Nat.succ) := by
  unfold pad inst
  simp only [sub, sub_ren_succ]
  rw [← inst, inst_ren_succ]

theorem padStep (A b a : Tm S) : Red (padded A b a) (afterPad A b a) := by
  unfold padded afterPad
  rw [ren_inst, ← padInst]
  exact .beta

def Erased (J : Paths P) : Prop :=
  ∀ {Γ A b a T}, D P (A :: Γ) (padded A b a) T →
    Follows J (A :: Γ) (padded A b a) (afterPad A b a)

private theorem padTyped (h : D P (A :: Γ) b B) (k : D P Γ A (sort s))
    (l : D P (A :: Γ) B (sort t)) (r : P.rule s t u) :
    D P (A :: Γ) (pad A b) (pi (A.ren Nat.succ) (B.ren Nat.succ)) := by
  have w : D P (A :: Γ) (A.ren Nat.succ) (sort s) := .wk k k
  exact .abs (.wk h w) (.prod (u := u) w (.wk l w) r)

theorem paddedTyped (g : D P Γ (app (lam A b) a) T) :
    ∃ U, D P (A :: Γ) (padded A b a) U := by
  obtain ⟨_, _, _, _, k, l, r, hb, ha⟩ := original g
  have w : D P (A :: Γ) (A.ren Nat.succ) (sort _) := .wk k k
  have f := padTyped (below hb k) w (below l k) r
  have d := Has.app f (.wk (.start k) w)
  rw [inst_ren_succ] at d
  exact ⟨_, .app (.abs d (.prod w (below l k) r)) (.wk ha k)⟩

theorem erasedTest (J : Paths P) : Cofinal J ↔ Erased J := by
  refine ⟨fun h _ _ _ _ _ g => h g (padStep _ _ _), fun e => force ?_⟩
  intro Γ A b a T g
  obtain ⟨_, _, _, _, k, _, _, _, ha⟩ := original g
  obtain ⟨_, w⟩ := paddedTyped g
  apply discharge k ha g (e w)
  · unfold padded pad
    have p := Red.beta (A := (A.ren Nat.succ).ren Nat.succ)
      (b := (b.ren (under Nat.succ)).ren Nat.succ) (a := var 1)
    rw [inst_ren_succ] at p
    exact .app (.lam .refl p) .refl
  · intro Y c r
    obtain ⟨_, _, eq, _, q⟩ := Root.fromLam r
    cases eq
    have v := q.sub (single (var 0))
    rw [← inst, inst_ren_succ] at v
    exact v

/-- The original triple is used for y. The extra triple is used for x. -/
def Repeats (P : Spec S) : Prop := ∀ {s t u}, P.rule s t u → ∃ v, P.rule s u v

def two (A B : Tm S) := pi A (pi (A.ren Nat.succ) (B.ren Nat.succ))
def binary (A b : Tm S) := lam A (pad A b)

def call (A f z a : Tm S) :=
  app (lam A (app (app (f.ren Nat.succ) (var 0)) (z.ren Nat.succ))) a

/-- The only test on paths: in order z, f, p are the newest declarations.
    The right side f p z is always neutral and in normal form. -/
def Open (J : Paths P) : Prop :=
  ∀ {Γ A T}, D P Γ (call A (var 1) (var 2) (var 0)) T →
    J.rel Γ (call A (var 1) (var 2) (var 0)) (app (app (var 1) (var 0)) (var 2))

private theorem cancel (b : Tm S) : (b.ren (under Nat.succ)).inst (var 0) = b := by
  rw [inst, sub_ren]
  have e : (fun i => single (var 0 : Tm S) (under Nat.succ i)) = var := by
    funext i; cases i <;> rfl
  rw [e, sub_id]

private theorem twoShift (A B : Tm S) :
    (two A B).ren Nat.succ = two (A.ren Nat.succ) (B.ren (under Nat.succ)) := by
  simp only [two, ren, ren_ren]
  rfl

private theorem callTyped {z} (hf : D P Γ f (two A B)) (hz : D P Γ z A)
    (ha : D P Γ a A) (hp : D P Γ (pi A B) (sort u)) :
    D P Γ (call A f z a) (B.inst a) := by
  obtain ⟨_, k⟩ := domain hp
  have d := Has.app (.wk hf k) (.start k)
  change D _ _ _ (((pi (A.ren Nat.succ) (B.ren Nat.succ)).ren (under Nat.succ)).inst _) at d
  rw [cancel] at d
  have q := Has.app d (.wk hz k)
  rw [inst_ren_succ] at q
  exact .app (.abs q hp) ha

private theorem weakenTwo {Z : Tm S} (h : D P Γ f (two A B)) (k : D P Γ Z (sort s)) :
    D P (Z :: Γ) (f.ren Nat.succ) (two (A.ren Nat.succ) (B.ren (under Nat.succ))) := by
  rw [← twoShift]
  exact .wk h k

private theorem openAt (h : Open J) (hz : D P Γ (var 0) A)
    (hf : D P Γ f (two A B)) (ht : D P Γ (two A B) (sort t))
    (ha : D P Γ a A) (hp : D P Γ (pi A B) (sort u)) :
    Follows J Γ (call A f (var 0) a) (app (app f a) (var 0)) := by
  obtain ⟨_, k⟩ := domain hp
  have d := Has.wk k ht
  have m := Has.start ht
  rw [twoShift] at m
  have w := callTyped (weakenTwo m d) (.wk (.wk hz ht) d) (.start d) (.wk (.wk hp ht) d)
  have p := J.inst w (.wk ha ht) (h w)
  have eq {A f z a b : Tm S} :
      (call A f z a).inst b = call (A.inst b) (f.inst b) (z.inst b) (a.inst b) := by
    simp only [call, inst, sub, sub_ren_succ, lift]
  rw [eq, inst_ren_succ] at p
  have q := J.inst (callTyped m (.wk hz ht) (.wk ha ht) (.wk hp ht)) hf p
  rw [eq, inst_ren_succ, inst_ren_succ, inst_ren_succ] at q
  refine ⟨_, q, ?_⟩
  change Red _ (app (app f ((a.ren Nat.succ).inst f)) (var 0))
  rw [inst_ren_succ]; exact .refl

private theorem family (rep : Repeats P) (k : D P Γ A (sort s))
    (l : D P (A :: Γ) B (sort t)) (r : P.rule s t u) (hb : D P (A :: Γ) b B) :
    ∃ v, D P Γ (two A B) (sort v) ∧ D P Γ (binary A b) (two A B) := by
  obtain ⟨v, q⟩ := rep r
  have w : D P (A :: Γ) (A.ren Nat.succ) (sort _) := .wk k k
  have mt : D P Γ (two A B) (sort v) := .prod k (.prod w (.wk l w) r) q
  exact ⟨v, mt, .abs (padTyped hb k l r) mt⟩

private theorem inside (A b a : Tm S) :
    Red (call A (binary A b) (var 0) a) (app (lam A b) a) := by
  have p := Red.beta (A := A.ren Nat.succ)
    (b := (pad A b).ren (under Nat.succ)) (a := var 0)
  rw [cancel] at p
  have q := Red.beta (A := A.ren Nat.succ) (b := b.ren Nat.succ) (a := var 1)
  rw [inst_ren_succ] at q
  exact .app (.lam .refl ((Red.app p .refl).trans q)) .refl

private theorem binaryRun (r : Red (app (binary A b) a) (lam X c)) :
    Red (b.inst a) (c.inst (var 0)) := by
  have l := rootLam (A := A) (b := pad A b) r
  rw [padInst] at l
  obtain ⟨_, _, e, _, h⟩ := Root.fromLam l
  cases e
  have q := h.sub (single (var 0))
  rw [← inst, inst_ren_succ] at q
  exact q

private theorem neutral (r : Red (app (app (var 1) (var 0)) (var 2)) T) :
    T = app (app (var 1) (var 0)) (var 2) := by
  apply r.preserve (Q := fun m => m = app (app (var 1) (var 0)) (var 2)) _ rfl
  intro x y e p
  cases e
  cases p with
  | app f z =>
    cases z
    cases f with
    | app l u => cases l; cases u; rfl

theorem openTest (rep : Repeats P) (J : Paths P) : Cofinal J ↔ Open J := by
  constructor
  · intro h Γ A T g
    obtain ⟨_, p, r⟩ := h g (show Red _ (app (app (var 1) (var 0)) (var 2)) from .beta)
    rwa [neutral r] at p
  · intro h
    apply force
    intro Γ A b a T g
    obtain ⟨B, s, t, u, k, l, r, hb, ha⟩ := original g
    have w : D P (A :: Γ) (A.ren Nat.succ) (sort s) := .wk k k
    obtain ⟨_, ht, hf⟩ := family rep w (below l k) r (below hb k)
    have p := openAt h (.start k) hf ht (.wk ha k) (.wk (.prod k l r) k)
    apply discharge k ha g p (inside _ _ _)
    intro Y c q
    rw [ren_inst]
    exact binaryRun q

def Products (J : Paths P) : Prop :=
  ∀ {Γ A B C s}, R P Γ (pi A B) (sort s) → J.rel (A :: Γ) B C →
    ∃ t, R P Γ (pi A C) (sort t)

def all (P : Spec S) : Paths P where
  rel _ := Red
  refl := .refl
  trans := Red.trans
  app := Red.app
  lam := Red.lam
  pi := Red.pi
  inst _ _ p := p.sub (single _)
  red p := p
  project p q := Conv.join (.trans (.symm (.red q)) (.red p))

theorem allCofinal (P : Spec S) : Cofinal (all P) := fun _ r => ⟨_, r, .refl⟩

theorem criterion (P : Spec S) : EP P ↔ ∃ J : Paths P, Erased J ∧ Products J := by
  constructor
  · intro ep
    refine ⟨all P, (erasedTest _).mp (allCofinal P), ?_⟩
    intro Γ A B C s hp h
    have g := Subject.reduction (Subject.sound hp) (Red.pi .refl h)
    exact ⟨_, Repair.exactSort (Repair.drop (ep _ _ _ g))⟩
  · rintro ⟨J, e, prod⟩
    apply Repair.sufficient
    intro Γ A B C s hp r
    obtain ⟨_, d⟩ := codomain (Subject.sound hp)
    obtain ⟨_, p, q⟩ := (erasedTest J).mpr e d r
    obtain ⟨_, g⟩ := prod hp p
    exact ⟨_, _, q, g⟩

theorem openCriterion (rep : Repeats P) : EP P ↔ ∃ J : Paths P, Open J ∧ Products J := by
  simp only [criterion P, ← openTest rep, ← erasedTest]

/-- Two successive arguments require the second sort of one rule to be
    the result sort of another. This is necessary even with conversion. -/
theorem chain {z} (g : D P Γ (app (app f a) z) T) :
    ∃ s t u x y, P.rule s t u ∧ P.rule x y t := by
  obtain ⟨_, _, d, _, _⟩ := parts g
  obtain ⟨_, _, k, l, c⟩ := parts d
  rcases regular k with ⟨_, no⟩ | ⟨_, prod⟩
  · cases no
  obtain ⟨_, _, _, _, hb, rule, _⟩ := parts prod
  obtain ⟨_, p, q⟩ := c.join
  obtain ⟨_, _, rfl, _, _⟩ := q.pi_inv
  obtain ⟨_, _, _, _, _, r, eq⟩ := parts (Subject.reduction (instantiate hb l) p)
  obtain ⟨_, v, w⟩ := eq.join
  have e := v.fromSort.symm.trans w.fromSort
  cases e
  exact ⟨_, _, _, _, _, rule, r⟩

namespace Control

def flat : Spec Bool := ⟨fun a b => a = false ∧ b = false,
  fun a b c => a = false ∧ b = false ∧ c = true⟩

def identity (P : Spec S) : Paths P where
  rel _ := Eq
  refl := rfl
  trans := Eq.trans
  app p q := by cases p; cases q; rfl
  lam p q := by cases p; cases q; rfl
  pi p q := by cases p; cases q; rfl
  inst _ _ p := by cases p; rfl
  red p := by cases p; exact .refl
  project p q := by cases p; exact ⟨_, rfl, q⟩

def o : Tm Bool := sort false
def redex := app (lam o (var 0)) o

theorem input : R flat [] redex o ∧ Red redex o := by
  have k : R flat [] o o := .ax ⟨rfl, rfl⟩
  have q : R flat [] (pi o o) (sort true) := .prod k (.wk k k) ⟨rfl, rfl, rfl⟩
  exact ⟨.app (B := o) (.abs (.start k) q) k, .beta⟩

theorem noTwo {Γ f a z T} (h : D flat Γ (app (app f a) z) T) : False := by
  obtain ⟨_, _, _, _, _, ⟨_, p, _⟩, _, _, q⟩ := chain h
  cases p.symm.trans q

theorem boundary : Open (identity flat) ∧ ¬ Cofinal (identity flat) ∧ ¬ Repeats flat := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ A T g
    exact (noTwo (Subject.reduction g (show Red _ (app (app (var 1) (var 0)) (var 2)) from .beta))).elim
  · intro h
    obtain ⟨_, e, p⟩ := h (Subject.sound input.1) input.2
    have eq : redex = o := Eq.trans e p.fromSort
    cases eq
  · intro h
    obtain ⟨_, _, e, _⟩ := h (s := false) (t := false) (u := true) ⟨rfl, rfl, rfl⟩
    cases e

theorem oneSort : Repeats Delay.P ∧ Open (all Delay.P) ∧ ¬ Open (identity Delay.P) := by
  have rep : Repeats Delay.P := fun _ => ⟨(), trivial⟩
  refine ⟨rep, (openTest rep _).mp (allCofinal _), ?_⟩
  intro h
  obtain ⟨_, e, p⟩ := (openTest rep _).mpr h (Subject.sound Probe.Control.input.1) Probe.Control.input.2
  have eq : Probe.Control.call = var 0 := Eq.trans e (by
    apply p.preserve (Q := fun t => t = var 0) _ rfl
    intro x y k q; cases k; cases q; rfl)
  cases eq

end Control
end FrontierResearch.Erasure
