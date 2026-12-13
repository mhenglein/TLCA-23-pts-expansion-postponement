import FrontierResearch.Slot
import FrontierResearch.WeakHead

namespace FrontierResearch.TwinStream
open Tm WeakHead Regular Uniqueness Diagonal Spines
universe u
variable {S : Type u} {a b c d x y z f m n T A B K : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {ρ : Nat → Nat}

/-- Only contractions at the root of the current head, with its arguments. -/
inductive Head : Tm S → Tm S → Prop where
  | nil {m : Tm S} : Head m m
  | cons {m n t : Tm S} : Step m n → Head n t → Head m t

theorem Head.red (h : Head m n) : Red m n := by
  induction h with
  | nil => exact .refl
  | cons k _ i => exact k.red.trans i

theorem Head.trans (h : Head m n) (k : Head n z) : Head m z := by
  induction h with
  | nil => exact k
  | cons p _ i => exact .cons p (i k)

theorem Head.left (h : Head m n) (a : Tm S) : Head (app m a) (app n a) := by
  induction h with
  | nil => exact .nil
  | cons p _ i => exact .cons (.left p) i

private theorem renameStep (k : Step m n) (ρ : Nat → Nat) : Step (m.ren ρ) (n.ren ρ) := by
  induction k with
  | root => rw [ren_inst]; exact .root
  | left _ i => exact .left i

theorem Head.ren (h : Head m n) (ρ : Nat → Nat) : Head (m.ren ρ) (n.ren ρ) := by
  induction h with
  | nil => exact .nil
  | cons p _ i => exact .cons (renameStep p ρ) i

/-- No enlargement of the endpoint. The residual step alternative
    is impossible when the original endpoint is already a product. -/
theorem Head.factor (h : Head m n) (p : Red m (pi A B)) : Red n (pi A B) := by
  induction h with
  | nil => exact p
  | cons k _ i =>
    rcases project k p with r | ⟨_, t, _⟩
    · exact i r
    · cases t

abbrev Rel (S : Type u) := Tm S → Tm S → Prop
variable {E : Rel S}

/-- Take the same nonempty path through literal product components
    on both sides. The final pair may occur in either order. -/
inductive Inside (E : Rel S) : Tm S → Tm S → Prop where
  | dom {a b c d : Tm S} : (E a c ∨ E c a) → Inside E (pi a b) (pi c d)
  | cod {a b c d : Tm S} : (E b d ∨ E d b) → Inside E (pi a b) (pi c d)
  | left {a b c d : Tm S} : Inside E a c → Inside E (pi a b) (pi c d)
  | right {a b c d : Tm S} : Inside E b d → Inside E (pi a b) (pi c d)

def Persists (E : Rel S) :=
  ∀ ⦃x y⦄, E x y → ∃ m n, Head x m ∧ Head y n ∧ (x = m ∨ y = n) ∧ Inside E m n

def depth : Tm S → Nat
  | pi a b => depth a + depth b + 1
  | _ => 0

def Meets (E : Rel S) (z : Tm S) :=
  ∃ x y, E x y ∧ Red x z ∧ Red y z

private theorem meetEither (e : E a b ∨ E b a) (p : Red a z) (q : Red b z) : Meets E z := by
  rcases e with e | e
  · exact ⟨_, _, e, p, q⟩
  · exact ⟨_, _, e, q, p⟩

private theorem parts (p : Red (pi a b) z) (q : Red (pi c d) z) :
    ∃ l r, Red a l ∧ Red c l ∧ Red b r ∧ Red d r ∧ depth l < depth z ∧ depth r < depth z := by
  obtain ⟨_, _, rfl, g, h⟩ := p.pi_inv
  obtain ⟨_, _, e, s, t⟩ := q.pi_inv
  cases e
  exact ⟨_, _, g, s, h, t, Nat.lt_succ_of_le (Nat.le_add_right _ _),
    Nat.lt_succ_of_le (Nat.le_add_left _ _)⟩

theorem Inside.smaller (i : Inside E x y) (p : Red x z) (q : Red y z) :
    ∃ r, Meets E r ∧ depth r < depth z := by
  induction i generalizing z with
  | dom e =>
    obtain ⟨_, _, l, k, _, _, u, _⟩ := parts p q
    exact ⟨_, meetEither e l k, u⟩
  | cod e =>
    obtain ⟨_, _, _, _, r, k, _, u⟩ := parts p q
    exact ⟨_, meetEither e r k, u⟩
  | left _ ih =>
    obtain ⟨_, _, l, k, _, _, u, _⟩ := parts p q
    obtain ⟨w, h, t⟩ := ih l k
    exact ⟨w, h, Nat.lt_trans t u⟩
  | right _ ih =>
    obtain ⟨_, _, _, _, r, k, _, u⟩ := parts p q
    obtain ⟨w, h, t⟩ := ih r k
    exact ⟨w, h, Nat.lt_trans t u⟩

theorem descend (h : Persists E) (k : Meets E z) :
    ∃ r, Meets E r ∧ depth r < depth z := by
  obtain ⟨x,y,e,p,q⟩ := k
  obtain ⟨m,n,l,r,c,i⟩ := h e
  have root : ∃ a b, z = pi a b := by
    rcases c with rfl | rfl
    · cases i <;> obtain ⟨_, _, k, _, _⟩ := p.pi_inv <;> exact ⟨_, _, k⟩
    · cases i <;> obtain ⟨_, _, k, _, _⟩ := q.pi_inv <;> exact ⟨_, _, k⟩
  obtain ⟨_, _, rfl⟩ := root
  exact i.smaller (l.factor p) (r.factor q)

/-- A common reduct would contain strictly smaller common reducts
    at every stage. There is no hypothesis of normalizability. -/
theorem separate (h : Persists E) (e : E x y) : ¬ Conv x y := by
  intro c
  obtain ⟨z, p, q⟩ := c.join
  have stop (k : Nat) (z : Tm S) (b : depth z < k) (j : Meets E z) : False := by
    induction k generalizing z with
    | zero => exact Nat.not_lt_zero _ b
    | succ k ih =>
      obtain ⟨r, w, t⟩ := descend h j
      exact ih r (Nat.lt_of_lt_of_le t (Nat.le_of_lt_succ b)) w
  exact stop _ z (Nat.lt_succ_self _) ⟨x,y,e,p,q⟩

/-- View the codomain of the *first domain*. The second class
    presents a literal product. Indices and branches may change. -/
structure Alternates (W V : Tm S → Prop) : Prop where
  first : ∀ {w : Tm S}, W w → ∃ a v b, Head w (pi (pi a v) b) ∧ V v
  second : ∀ {v : Tm S}, V v → ∃ a w b, v = pi (pi a w) b ∧ W w

variable {W V : Tm S → Prop}

theorem apart (h : Alternates W V) (w : W x) (v : V y) : ¬ Conv x y := by
  refine separate (E := fun a b => W a ∧ V b) ?_ ⟨w,v⟩
  rintro m n ⟨a,b⟩
  obtain ⟨_, _, _, l, k⟩ := h.first a
  obtain ⟨_, _, _, rfl, j⟩ := h.second b
  exact ⟨_, _, l, .nil, .inr rfl, .left (.cod (.inr ⟨j,k⟩))⟩

/-- The final identity may carry *any* annotation. A variable-headed
    function may already have arguments of its own. -/
theorem noIdentity {i} (h : Alternates W V) (k : Saturation.AtHead i f)
    (u : D P Γ f K) (p : Red K (pi (pi A B) T)) (w : W (A.ren Nat.succ)) (v : V B) :
    ¬ D P Γ (app f (lam x (var 0))) y := by
  intro bad
  cases view bad with
  | app g d _ =>
    have c := (piParts ((Conv.red p).symm.trans (uniqueHead k u g))).1
    obtain ⟨l, r⟩ := piParts (c.trans (Slot.identityType d))
    exact apart h w v ((convRen l Nat.succ).trans r.symm)

end FrontierResearch.TwinStream
