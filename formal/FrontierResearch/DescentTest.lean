import FrontierResearch.Stream

namespace FrontierResearch.DescentTest
open Tm Regular Delay Descent FrontierResearch.Stream
variable {k : Nat}

structure Level (k : Nat) where
  W : Term
  B : Term
  T : Term
  x : Closed W
  y : Closed B
  z : Closed T
  w : R P [] W star
  b : R P [] B star
  t : R P [] T star
  p : Red W (pi star T)
  q : Red B T
  hard : Deep k W
  path : Trace k T

def start : Level 0 where
  W := pi star star
  B := star
  T := star
  x := closedStar.prod closedStar
  y := closedStar
  z := closedStar
  w := arrow (.ax trivial) (.ax trivial) closedStar
  b := .ax trivial
  t := .ax trivial
  p := .refl
  q := .refl
  hard := fun {_ _ _ _ _ _} _ _ _ => Nat.zero_le _
  path := .star

def step (l : Level k) : Level (k+1) where
  W := next l.W l.B
  B := other l.W l.B
  T := out l.W l.B
  x := closedNext l.x l.y
  y := closedOther l.x l.y
  z := closedOut l.x l.y
  w := (typed l.x l.y l.w l.b l.p l.q).1
  b := (typed l.x l.y l.w l.b l.p l.q).2
  t := (sortedOut l.x l.y l.z l.w l.b l.t l.p l.q l.path).1
  p := head l.x l.y
  q := tail l.x l.y
  hard := deeper l.x l.y l.hard
  path := (sortedOut l.x l.y l.z l.w l.b l.t l.p l.q l.path).2

def family : ∀ k, Level k
  | 0 => start
  | k+1 => step (family k)

def ctx (W : Term) := [W.ren Nat.succ, star]
def call : Term := app (var 0) (var 1)

/-- The trace bound is attained by a sorted assignment to the same
    call, in the exact two-variable context of Pair.Test. -/
theorem witness (l : Level k) :
    R P (ctx l.W) call l.T ∧ R P (ctx l.W) l.T star ∧ Trace k l.T := by
  have s : R P [] star star := .ax trivial
  have w := Has.wk l.w s
  have d : R P (ctx l.W) (var 0) ((l.W.ren Nat.succ).ren Nat.succ) := .start w
  rw [l.x.renames, l.x.renames] at d
  have x : R P (ctx l.W) (var 1) star := .wk (.start s) w
  have c : R P (ctx l.W) call (l.T.inst (var 1)) := .app (.reduce rfl d l.p) x
  have t := Has.wk (Has.wk l.t s) w
  rw [l.z.renames, l.z.renames] at t
  rw [l.z.inst] at c
  exact ⟨c, t, l.path⟩

theorem lower (l : Level k) {C : Term} {j : Nat} (g : R P (ctx l.W) call C)
    (t : Trace j C) : k ≤ j :=
  ((l.hard.ren Nat.succ).ren Nat.succ).variable .zero g t

theorem sharp (k : Nat) :
    ∃ W T, R P [] W star ∧ R P [] star star ∧ R P (ctx W) call T ∧
      R P (ctx W) T star ∧ Trace k T ∧
      ∀ C j, R P (ctx W) call C → Trace j C → k ≤ j := by
  let l := family k
  obtain ⟨h, b, t⟩ := witness l
  exact ⟨l.W, l.T, l.w, .ax trivial, h, b, t, fun _ _ => lower l⟩

/-- In a productive sequence the next two type annotations may have
    reduced by different amounts. They must be present at every exposure. -/
def Follows (W V : Term) : Prop :=
  ∀ {A B}, Red W (pi A B) →
    ∃ Z X Y, Red V X ∧ Red V Y ∧ Red (Forcing.pattern Z X Y) B

theorem liftDepth {W V : Term} (closed : Closed W) (step : Follows W V)
    (h : Deep k V) : Deep (k+1) W := by
  intro σ A B a C j p q t
  rw [closed _] at p
  obtain ⟨Z, X, Y, x, y, d⟩ := step p
  have g := (d.sub (single a)).trans q
  let τ := lift (single a)
  change Red (Forcing.pattern (Z.sub (single a)) (X.sub τ) (Y.sub (lift τ))) C at g
  exact Forcing.force ((h.red x).sub τ) ((h.red y).sub (lift τ)) g t

theorem finiteStep (l : Level k) : Follows (DescentTest.step l).W l.W := by
  intro A B p
  exact ⟨_, _, _, .refl, .refl, belowHead l.x l.y p⟩

theorem refute {W : Nat → Term} {B : Term}
    (closed : ∀ i, Closed (W i)) (step : ∀ i, Follows (W i) (W (i+1)))
    (w : R P [] (W 0) star) (p : Red (W 0) (pi star B)) : ¬ EP P := by
  have all (n i : Nat) : Deep n (W i) := by
    induction n generalizing i with
    | zero => exact fun {_ _ _ _ _ _} _ _ _ => Nat.zero_le _
    | succ _ ih => exact liftDepth (closed _) (step _) (ih _)
  exact obstruction w p (fun k => all k 0)

/-- Why a plain recursion with a variable-headed tail gets stuck.
    This only concerns the proposed open step. -/
inductive Neutral : Term → Prop
  | var {i} : Neutral (.var i)
  | app {f a} : Neutral f → Neutral (.app f a)

theorem Neutral.red {W V} (h : Neutral W) (r : Red W V) : Neutral V := by
  apply r.preserve (Q := Neutral) _ h
  intro m t n d
  induction n generalizing t with
  | var => cases d; exact .var
  | app f ih =>
    cases d with
    | app p _ => exact .app (ih p)
    | beta => cases f

theorem blocked {W a T : Term} {Γ : List Term} {i} (h : Neutral W)
    (l : Lookup Γ i W) : ¬ D P Γ (app (var i) a) T := by
  intro g
  cases Uniqueness.view g with
  | app f _ _ =>
    cases Uniqueness.view f with
    | varAt e c =>
      cases Uniqueness.lookupEq l e
      obtain ⟨_, u, v⟩ := c.join
      obtain ⟨_, _, rfl, _, _⟩ := v.pi_inv
      cases h.red u

theorem blockedIdentity {W Y a T : Term} {Γ : List Term} {i} (h : Neutral W)
    (l : Lookup Γ i W) : ¬ D P Γ (app (app (ident Y) (var i)) a) T := by
  intro g
  exact blocked h l (a := a) (T := T) (Subject.reduction g (.app .beta .refl))

end FrontierResearch.DescentTest
