import FrontierResearch.Jump

/-!
A looping family specialized to the self-typed sort. See sources/README.md
for Hurkens' construction, the looping variant, and the choice of the step.
-/
namespace FrontierResearch.Loop
open Tm

abbrev Term := Tm Unit
def s : Term := sort ()
def arr (A B : Term) := pi A (B.ren Nat.succ)
def pow (A : Term) := arr A s
def U : Term := pi s (arr (arr (pow (pow (var 0))) (var 0)) (pow (pow (var 0))))

-- τ : P P U → U. Its final body is t (λx. p (f (x X f))).
def tau : Term :=
  lam (pow (pow U)) (lam s (lam (arr (pow (pow (var 0))) (var 0)) (lam (pow (var 1))
    (app (var 3) (lam U (app (var 1) (app (var 2) (app (app (var 0) (var 3)) (var 2)))))))))

def sigma (x : Term) := app (app x U) tau
def shift (x : Term) := app tau (sigma x)
def plus (p : Term) := lam U (app (p.ren Nat.succ) (shift (var 0)))
def step (c : Term) := lam (pow U) (app (c.ren Nat.succ) (plus (var 0)))
def ind (p : Term) :=
  pi U (arr (app (sigma (var 0)) (p.ren Nat.succ)) (app (p.ren Nat.succ) (var 0)))
def omega : Term := app tau (lam (pow U) (ind (var 0)))
def diag (x : Term) :=
  pi (pow U) (arr (app (sigma (x.ren Nat.succ)) (var 0))
    (app (var 0) (shift (x.ren Nat.succ))))
def delta : Term := lam U (arr (diag (var 0)) s)

-- Replace falsity by ★. At the last use of the contradiction, apply
-- the freely chosen step F : ★ → ★ instead of returning directly.
def lemmaH : Term :=
  lam (pow U) (lam (ind (var 0)) (app (app (var 0) omega) (plus (var 0))))

def frame (X : Term) := pi (pow (arr X X)) (app (var 0) (lam (X.ren Nat.succ) (var 0)))
def F : Term := lam s (frame (var 0))
def call (c h : Term) := app (app (app c delta) h) (step c)
def proofH : Term :=
  lam U (lam (app (sigma (var 0)) delta)
    (lam (diag (var 1)) (app F (call (var 0) (var 1)))))

def seed := call lemmaH proofH

/-- Two simple head computations suffice for arbitrarily many unfolds.
    No equality of a loop with its tail is claimed. -/
def Left (c : Term) : Prop :=
  ∀ p h, Red (app (app c p) h) (app (app h omega) (plus h))

def Right (h : Term) : Prop :=
  ∀ x y c, Red (app (app (app h x) y) c) (app F (call c y))

theorem left : Left lemmaH := by
  intro p h
  exact .trans (.app .beta .refl) .beta

theorem right : Right proofH := by
  intro x y c
  apply Red.trans (.app (.app .beta .refl) .refl)
  apply Red.trans (.app .beta .refl)
  refine Red.trans .beta ?_
  change Red (app F (app (app (app c delta) ((y.ren Nat.succ).inst c)) (step c))) _
  rw [inst_ren_succ]
  exact .refl

theorem nextLeft {c} (u : Left c) : Left (step c) := by
  intro p h
  apply Red.trans (.app .beta .refl)
  change Red (app (app ((c.ren Nat.succ).inst p) _) h) _
  rw [inst_ren_succ]
  exact u _ _

theorem nextRight {h} (v : Right h) : Right (plus h) := by
  intro x y c
  apply Red.trans (.app (.app .beta .refl) .refl)
  change Red (app (app (app ((h.ren Nat.succ).inst x) _) y) c) _
  rw [inst_ren_succ]
  exact v _ _ _

theorem unfoldCall {c h} (u : Left c) (v : Right h) :
    Red (call c h) (frame (call (step c) (plus h))) := by
  apply Red.trans (.app (u delta h) .refl)
  apply Red.trans (v omega (plus h) (step c))
  exact .beta

end FrontierResearch.Loop
