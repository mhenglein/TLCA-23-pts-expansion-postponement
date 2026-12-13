import FrontierResearch.BlockedCalls.Engine

namespace FrontierResearch.BlockedCalls
open Tm TwinStream Regular FrontierResearch.Loop
open WrappedCalls.Projection WrappedCalls.Descent
open WrappedCalls.Loop (C handler)
open Delay (P)

/-- The C018 code with the operation still a variable. -/
def openH : Nat → Term
  | 0 => handler (var 3)
  | i+1 => plus (openH i)

def program (i : Nat) := call (C i) (openH i)

private theorem left (i : Nat) (p h : Term) :
    Head (app (app (C i) p) h) (app (app h omega) (plus h)) := by
  induction i generalizing p with
  | zero => exact .cons (.left .root) (.cons .root .nil)
  | succ i ih =>
    refine .cons (.left .root) ?_
    change Head (app (app (((C i).ren Nat.succ).inst p) _) h) _
    rw [inst_ren_succ]
    exact ih _

private theorem right (i : Nat) (x y c : Term) :
    Head (app (app (app (openH i) x) y) c) (app (var 0) (call c y)) := by
  induction i generalizing x with
  | zero =>
    refine .cons (.left (.left .root)) (.cons (.left .root) (.cons .root ?_))
    change Head (app (var 0) (app (app (app c delta) ((y.ren Nat.succ).inst c)) (step c))) _
    rw [inst_ren_succ]
    exact .nil
  | succ i ih =>
    refine .cons (.left (.left .root)) ?_
    change Head (app (app (app (((openH i).ren Nat.succ).inst x) _) y) c) _
    rw [inst_ren_succ]
    exact ih _

theorem unfolding (i : Nat) : Head (program i) (app (var 0) (program (i+1))) :=
  ((left i delta (openH i)).left (step (C i))).trans
    (right i omega (plus (openH i)) (step (C i)))

theorem seed : R P [arr s s] (program 0) s ∧ FreeOfId (program 0) = true := by
  have a : R P [] s s := .ax trivial
  have p : R P [] (arr s s) s := .prod a (.wk a a) trivial
  refine ⟨?_,rfl⟩
  apply Certify.sound (k := 31) (valid (Has.start p))
  rfl

/-- Every closed operation of the displayed type with both open
    checks passes the projection test at every index. No assumption
    that the open body can expose a product. -/
theorem indexed {b : Term} (g : D P [] (lam s b) (arr s s)) (c : Clean b)
    (v : Acc Project b) (i : Nat) : Acc Project ((program i).inst (lam s b)) :=
  engine program (Subject.sound seed.1) seed.2 unfolding g c v i

theorem allMatching {b : Term} (g : D P [] (lam s b) (arr s s)) (c : Clean b)
    (v : Acc Project b) (i : Nat) : Acc (Move true) ((program i).inst (lam s b)) := by
  have a := projected (indexed g c v i)
  generalize e : (program i).inst (lam s b) = m at a ⊢
  clear e
  induction a with
  | intro m _ ih => exact .intro _ fun _ w => ih _ (matching w)

end FrontierResearch.BlockedCalls
