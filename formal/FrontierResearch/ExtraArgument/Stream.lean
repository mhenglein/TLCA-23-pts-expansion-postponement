import FrontierResearch.DemandTest

/-!
The C018 loop returning a function ★ → ★. One argument can therefore
change between unfoldings. The step F is open, even in the head equations.
-/
namespace FrontierResearch.ExtraArgument
open Tm Regular Loop TwinStream
open Delay (P)
open DemandTest (C)

def shift1 (x : Term) := x.ren Nat.succ
def family := arr s s
def op := arr family family
def predTy := lam U (arr (diag (var 0)) family)
def recur (c h : Term) := app (app (app c predTy) h) (step c)
def startH (F : Term) : Term :=
  lam U (lam (app (sigma (var 0)) predTy)
    (lam (diag (var 1)) (app (shift1 (shift1 (shift1 F))) (recur (var 0) (var 1)))))
def H (F : Term) : Nat → Term
  | 0 => startH F
  | i+1 => plus (H F i)
def stream (F : Term) (i : Nat) := recur (C i) (H F i)

private theorem left (i : Nat) (p h : Term) :
    Head (app (app (C i) p) h) (app (app h omega) (plus h)) := by
  induction i generalizing p with
  | zero => exact .cons (.left .root) (.cons .root .nil)
  | succ i ih =>
    refine .cons (.left .root) ?_
    change Head (app (app (((C i).ren Nat.succ).inst p) _) h) _
    rw [inst_ren_succ]
    exact ih _

private theorem right (F : Term) (i : Nat) (x y c : Term) :
    Head (app (app (app (H F i) x) y) c) (app F (recur c y)) := by
  induction i generalizing x with
  | zero =>
    refine .cons (.left (.left .root)) (.cons (.left .root) (.cons .root ?_))
    change Head (app (((((shift1 (shift1 (shift1 F))).sub (lift (lift (single x)))).sub
      (lift (single y)))).inst c) (app (app (app c predTy) ((y.ren Nat.succ).inst c)) (step c))) _
    unfold shift1
    rw [sub_ren_succ, sub_ren_succ, sub_ren_succ, inst_ren_succ, inst_ren_succ]
    change Head (app (((F.ren Nat.succ).inst x).ren Nat.succ |>.inst y) (recur c y)) _
    rw [inst_ren_succ, inst_ren_succ]
    exact .nil
  | succ i ih =>
    refine .cons (.left (.left .root)) ?_
    change Head (app (app (app (((H F i).ren Nat.succ).inst x) _) y) c) _
    rw [inst_ren_succ]
    exact ih _

theorem unfoldStream (F : Term) (i : Nat) :
    Head (stream F i) (app F (stream F (i+1))) :=
  ((left i predTy (H F i)).left (step (C i))).trans (right F i omega (plus (H F i)) (step (C i)))

theorem openSeed : R P [op] (stream (var 0) 0) family := by
  have d : R P [] op s := Certify.certificate (k := 12) rfl
  exact Certify.sound (k := 30) (valid (Has.start d)) rfl

end FrontierResearch.ExtraArgument
