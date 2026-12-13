import FrontierResearch.Layers

namespace FrontierResearch.Probe
open Tm Regular
universe u
variable {S : Type u}

/-- Raw paths. No typing, head selection, or backward closure assumed. -/
structure Paths (S : Type u) where
  rel : Tm S → Tm S → Prop
  refl : ∀ {a}, rel a a
  trans : ∀ {a b c}, rel a b → rel b c → rel a c
  app : ∀ {a b c d}, rel a b → rel c d → rel (.app a c) (.app b d)
  lam : ∀ {a b c d}, rel a b → rel c d → rel (.lam a c) (.lam b d)
  pi : ∀ {a b c d}, rel a b → rel c d → rel (.pi a c) (.pi b d)
  sub : ∀ {a b}, rel a b → ∀ σ, rel (a.sub σ) (b.sub σ)
  red : ∀ {a b}, rel a b → Red a b
  project : ∀ {a b c}, rel a b → Red a c → ∃ d, rel c d ∧ Red b d

-- In the open term the free indices 3, 2, 1 stand for v, f, z.
-- The extra slot 0 is used by the typed control below.
def W : Tm S := app (lam (var 3) (app (var 3) (var 0))) (var 1)
def V : Tm S := app (var 2) (var 1)

def Cofinal (J : Paths S) : Prop :=
  ∀ {a b}, Red a b → ∃ t, J.rel a t ∧ Red b t

variable {J : Paths S} {L M a b c d A B T : Tm S}

private theorem fixed {i} (p : Red (var i) b) : b = var i := by
  generalize e : var i = x at p
  rw [← e]
  induction p with
  | refl => exact e.symm
  | trans _ _ j k => exact k (j e).symm
  | _ => cases e

theorem neutral (p : Red V b) : b = V := by
  generalize e : V = x at p
  rw [← e]
  induction p with
  | refl => exact e.symm
  | trans _ _ j k => exact k (j e).symm
  | app f a => cases e; rw [fixed f, fixed a]; rfl
  | _ => cases e

/-- If a call has not contracted at the root, its annotation is still
    a reduct of the original one. Otherwise it lies below the contractum. -/
private theorem split (p : Red (app (lam L b) a) T) :
    Red (b.inst a) T ∨ ∃ X y z, T = app (lam X y) z ∧ Red L X ∧ Red b y ∧ Red a z := by
  generalize e : app (lam L b) a = x at p
  induction p generalizing L b a with
  | refl => exact .inr ⟨_, _, _, e.symm, .refl, .refl, .refl⟩
  | trans _ q i j =>
    rcases i e with t | ⟨_, _, _, rfl, u, v, w⟩
    · exact .inl (t.trans q)
    rcases j rfl with t | ⟨_, _, _, rfl, h, k, m⟩
    · exact .inl (((v.sub (single a)).trans (Root.arg _ w)).trans t)
    · exact .inr ⟨_, _, _, rfl, u.trans h, v.trans k, w.trans m⟩
  | beta => cases e; exact .inl .refl
  | app f x =>
    cases e
    obtain ⟨_, _, rfl, h, k⟩ := Root.fromLam f
    exact .inr ⟨_, _, _, rfl, h, k, x⟩
  | _ => cases e

private theorem cancel (b : Tm S) :
    ((b.ren (under Nat.succ)).inst (var 0)) = b := by
  rw [inst, sub_ren]
  have e : (fun i => single (var 0 : Tm S) (under Nat.succ i)) = var := by
    funext i; cases i <;> rfl
  rw [e, sub_id]

/-- Instantiate f with a function whose binder need not have the same
    annotation as the enclosing binder. Contract the inner redex first. -/
private theorem tag (h : J.rel W V) (A b a M : Tm S) :
    ∃ t, J.rel (app (lam A b) a) t ∧ Red (app (lam M b) a) t := by
  let σ : Nat → Tm S
    | 1 => a
    | 2 => lam M b
    | _ => A
  have p : J.rel
      (app (lam A (app (lam (M.ren Nat.succ) (b.ren (under Nat.succ))) (var 0))) a)
      (app (lam M b) a) := J.sub h σ
  have r : Red (app (lam (M.ren Nat.succ) (b.ren (under Nat.succ))) (var 0)) b := by
    have z := Red.beta (A := M.ren Nat.succ) (b := b.ren (under Nat.succ)) (a := var 0)
    rwa [cancel] at z
  exact J.project p (.app (.lam .refl r) .refl)

theorem head (h : J.rel W V) (A b a : Tm S) :
    ∃ t, J.rel (app (lam A b) a) t ∧ Red (b.inst a) t := by
  obtain ⟨_, p, u⟩ := tag h A b a (var 0)
  obtain ⟨_, q, v⟩ := tag h A b a (var 1)
  obtain ⟨_, k, r⟩ := J.project q (J.red p)
  refine ⟨_, J.trans p k, ?_⟩
  rcases split (u.trans (J.red k)) with a | ⟨_, _, _, eq, e, _, _⟩
  · exact a
  rcases split (v.trans r) with a | ⟨_, _, _, eq', e', _, _⟩
  · exact a
  rw [fixed e] at eq
  rw [fixed e'] at eq'
  cases eq.symm.trans eq'


theorem force (h : J.rel W V) : Cofinal J := by
  intro a b r
  induction r with
  | refl => exact ⟨_, J.refl, .refl⟩
  | trans _ _ i j =>
    obtain ⟨_, p, s⟩ := i
    obtain ⟨_, q, t⟩ := j
    obtain ⟨_, u, v⟩ := J.project q s
    exact ⟨_, J.trans p u, t.trans v⟩
  | beta => exact head h _ _ _
  | app _ _ i j =>
    obtain ⟨_, p, s⟩ := i
    obtain ⟨_, q, t⟩ := j
    exact ⟨_, J.app p q, .app s t⟩
  | lam _ _ i j =>
    obtain ⟨_, p, s⟩ := i
    obtain ⟨_, q, t⟩ := j
    exact ⟨_, J.lam p q, .lam s t⟩
  | pi _ _ i j =>
    obtain ⟨_, p, s⟩ := i
    obtain ⟨_, q, t⟩ := j
    exact ⟨_, J.pi p q, .pi s t⟩

theorem exactTest (J : Paths S) : Cofinal J ↔ J.rel W V := by
  refine ⟨fun h => ?_, force⟩
  obtain ⟨_, u, v⟩ := h (show Red W V from .beta)
  rwa [neutral v] at u

def unrestricted (S : Type u) : Paths S where
  rel := Red
  refl := .refl
  trans := Red.trans
  app := Red.app
  lam := Red.lam
  pi := Red.pi
  sub := Red.sub
  red := fun r => r
  project := fun p q => Conv.join (.trans (.symm (.red q)) (.red p))

/-- The only typed property of the paths used below. -/
def Products (P : Spec S) (J : Paths S) : Prop :=
  ∀ {Γ A B C s}, R P Γ (pi A B) (sort s) → J.rel B C →
    ∃ t, R P Γ (pi A C) (sort t)

theorem sufficient {P : Spec S} (h : J.rel W V) (g : Products P J) : EP P := by
  apply Repair.sufficient
  intro Γ A B C s hp r
  obtain ⟨_, p, q⟩ := force h r
  obtain ⟨_, t⟩ := g hp p
  exact ⟨_, _, q, t⟩

theorem criterion (P : Spec S) : EP P ↔ ∃ J : Paths S, J.rel W V ∧ Products P J := by
  constructor
  · intro ep
    refine ⟨unrestricted S, (show Red W V from .beta), ?_⟩
    intro Γ A B C s hp p
    have d := Subject.reduction (Subject.sound hp) (Red.pi .refl p)
    obtain ⟨_, r, h⟩ := Repair.drop (ep _ _ _ d)
    rw [r.fromSort] at h
    exact ⟨_, h⟩
  · rintro ⟨_, h, g⟩
    exact sufficient h g


def identityPaths (S : Type u) : Paths S where
  rel := Eq
  refl := rfl
  trans := Eq.trans
  app p q := by cases p; cases q; rfl
  lam p q := by cases p; cases q; rfl
  pi p q := by cases p; cases q; rfl
  sub p _ := by cases p; rfl
  red p := by cases p; exact .refl
  project p q := by cases p; exact ⟨_, rfl, q⟩

theorem negative (S : Type u) : ¬ Cofinal (identityPaths S) := by
  intro h
  have bad : (W : Tm S) = V := (exactTest _).mp h
  cases bad

namespace Control
open Delay (P star)

def Γ₁ := [star]
def Γ₂ := pi (var 0) star :: Γ₁
def Γ₃ := var 1 :: Γ₂
def Γ₄ := app (var 1) (var 0) :: Γ₃
def call : Tm Unit := app (lam W (var 0)) (var 0)

/-- The context v : ★, f : v → ★, z : v, q : f z and all premises
    needed to call the identity on W with q. -/
theorem premises :
    R P Γ₄ W star ∧ R P Γ₄ (lam W (var 0)) (pi V (W.ren Nat.succ)) ∧
    R P Γ₄ (var 0) V := by
  have s : R P [] star star := .ax trivial
  have v : R P Γ₁ (var 0) star := .start s
  have F : R P Γ₁ (pi (var 0) star) star := .prod v (.wk (.wk s s) v) trivial
  have Z : R P Γ₂ (var 1) star := .wk v F
  have z : R P Γ₃ (var 0) (var 2) := .start Z
  have f : R P Γ₃ (var 1) (pi (var 2) star) := .wk (.start F) Z
  have Q : R P Γ₃ (app (var 1) (var 0)) star := .app (B := star) f z
  have u : R P Γ₄ (var 3) star := .wk (.wk Z Z) Q
  have d : R P (var 3 :: Γ₄) (app (var 3) (var 0)) star :=
    .app (B := star) (.wk (.wk f Q) u) (.start u)
  have p : R P Γ₄ (pi (var 3) star) star :=
    .prod u (.wk ((valid Q).extend Q |>.sorts (s := ()) (t := ()) trivial) u) trivial
  have w : R P Γ₄ W star := .app (B := star) (.abs d p) (.wk z Q)
  exact ⟨w, .reduce rfl (.abs (.start w) (.prod (u := ()) w (.wk w w) trivial))
    (.pi .beta .refl), .start Q⟩

theorem input : R P Γ₄ call W ∧ Red call (var 0) := by
  have h := Has.app premises.2.1 premises.2.2
  rw [inst_ren_succ] at h
  exact ⟨h, .beta⟩

private theorem newest {Γ : List (Tm Unit)} {U X : Tm Unit}
    (h : R P (X :: Γ) (var 0) U) : Red (X.ren Nat.succ) U := by
  generalize eg : X :: Γ = Δ at h
  generalize em : (var 0 : Tm Unit) = m at h
  induction h with
  | start => cases eg; exact .refl
  | @wk _ m _ _ _ _ _ _ _ => cases m <;> cases em
  | reduce _ _ r i => exact (i eg em).trans r
  | conv bad => cases bad
  | _ => cases em

theorem typedTest (J : Paths Unit) :
    (∃ U, J.rel W U ∧ R P Γ₄ (var 0) U) ↔ Cofinal J := by
  rw [exactTest]
  constructor
  · rintro ⟨U, r, h⟩
    have d : Red V U := newest h
    rwa [neutral d] at r
  · exact fun k => ⟨_, k, premises.2.2⟩

end Control
end FrontierResearch.Probe
