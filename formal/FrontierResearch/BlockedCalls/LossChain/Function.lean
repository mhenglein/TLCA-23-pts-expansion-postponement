import FrontierResearch.BlockedCalls.LossChain.Programs

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence

open FrontierResearch.Loop
open WrappedCalls.Checks
open WrappedCalls.Loop (C)
open Delay (P)

def bit := arr s (arr s s)
def yes := lam s (lam s (var 1))
def no := lam s (lam s (app (lam s (var 1)) s))
def result := arr bit (arr s s)
def op := lam result (lam bit (lam s
  (app (app (var 1) (app (app (var 2) no) (var 0))) (var 0))))

def deltaF := lam U (arr (diag (var 0)) result)
def recur (c h : Term) := app (app (app c deltaF) h) (step c)
def H : Nat → Term
  | 0 => lam U (lam (app (sigma (var 0)) deltaF)
      (lam (diag (var 1)) (app op (recur (var 0) (var 1)))))
  | i+1 => plus (H i)
def fn (i : Nat) := recur (C i) (H i)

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
    Head (app (app (app (H i) x) y) c) (app op (recur c y)) := by
  induction i generalizing x with
  | zero =>
    refine .cons (.left (.left .root)) (.cons (.left .root) (.cons .root ?_))
    change Head (app op (app (app (app c deltaF) ((y.ren Nat.succ).inst c)) (step c))) _
    rw [inst_ren_succ]
    exact .nil
  | succ i ih =>
    refine .cons (.left (.left .root)) ?_
    change Head (app (app (app (((H i).ren Nat.succ).inst x) _) y) c) _
    rw [inst_ren_succ]
    exact ih _

theorem fnNext (i : Nat) : Strict (fn i) (app op (fn (i+1))) := by
  have j := ((left i deltaF (H i)).left (step (C i))).trans
    (right i omega (plus (H i)) (step (C i)))
  change Head (fn i) (app op (fn (i+1))) at j
  generalize e : fn i = x at j
  cases j with
  | nil => cases e
  | cons u v => exact ⟨_,u,v⟩

theorem checkFn : R P [] (fn 0) result := by
  apply Certify.sound (k := 35) ⟨fun h => .ax h,fun h => by cases h⟩
  rfl


theorem checked (i : Nat) : D P [] (fn i) result ∧ FreeOfId (fn i) = true := by
  induction i with
  | zero => exact ⟨Subject.sound checkFn,rfl⟩
  | succ i ih =>
    obtain ⟨_,a,b⟩ := fnNext i
    have h : Head (fn i) (app op (fn (i+1))) := .cons a b
    have e := (Bool.and_eq_true _ _).mp (freeHead ih.2 h) |>.2
    cases view (Subject.reduction ih.1 h.red) with
    | app g u _ =>
      cases view g with
      | abs _ r v =>
        have j := (piParts v).1
        obtain ⟨_,z⟩ := domain r
        exact ⟨.conv rfl u z j.symm,e⟩

theorem controlTower : Tower fn (fun _ => op) := by
  refine ⟨fnNext,?_,fun _ _ => rfl,fun i => freeRecord (checked i).1 (checked i).2⟩
  intro i
  have c : Shut (C i) := by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro σ
      simp only [C,step,sub,sub_ren_succ,ih _]
      rfl
  have v : Shut (H i) := by
    clear c
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro σ
      simp only [H,plus,sub,sub_ren_succ,ih _]
      rfl
  intro σ
  simp only [fn,recur,step,sub,sub_ren_succ,c _,v _]
  rfl

end FrontierResearch.BlockedCalls.LossChain