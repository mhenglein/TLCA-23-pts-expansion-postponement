import FrontierResearch.AppliedHoleTest
import FrontierResearch.DelayedTreeControl

namespace FrontierResearch.AppliedHole
open Tm Regular
open Loop (Term s)
open Delay (P)
variable {A B T U f g b c a d m n t r p u v : Term} {i j k l : Nat}

variable {o : Term}

open BareResult (Bare)
open ExtraArgument.Fixed (NF)
open DelayedTree (Cover Chain)
open TypeChange (Tree)

/-- v:★, u:v, h:★ → ★. A parameter x:v → (★ → ★)
    supplies the head. Its only occurrence is applied to u. -/
def ctx : List Term := [arrow, var 0, s]
def param : Term := pi (var 2) arrow
def supply : Term := lam (var 2) (var 1)
def core : Term := pi arrow (app (app (var 1) (var 3)) (app (var 0) s))
def request : Term := app (lam param core) supply
def goalType : Term := family 0 s

theorem takes : Red request goalType :=
  .trans .beta (.pi .refl (.app .beta .refl))

theorem formed : R P ctx request s := by
  have t : R P [] s s := .ax trivial
  have x := Has.start t
  have u := arrowSorted ((valid x).extend x)
  have v : Valid P .only ctx := (valid u).extend u
  have a : R P ctx (var 2) s := v.vars (.succ (.succ .zero))
  have d : R P ctx param s := .prod a (.wk (arrowSorted v) a) trivial
  have k : R P ctx supply param := .abs ((v.extend a).vars (.succ .zero)) d
  have w := v.extend d
  have e := arrowSorted w
  have z := w.extend e
  have f : R P (arrow :: param :: ctx) (app (var 1) (var 3)) arrow :=
    .app (B := arrow) (A := var 4) (z.vars (.succ .zero))
      (z.vars (.succ (.succ (.succ .zero))))
  have g : R P (arrow :: param :: ctx) (app (var 0) s) s :=
    .app (B := s) (z.vars .zero) (z.sorts trivial)
  have m : R P (param :: ctx) core s := .prod e (.app (B := s) f g) trivial
  exact .app (B := s) (.abs m (.prod (u := ()) d (w.sorts (t := ()) trivial) trivial)) k

theorem goalSorted : R P ctx goalType s := (ready formed (.red takes)).familySort

theorem notTree (n : Bare b) (g : ¬ Tree b) (x : Red m b)
    (y : Red m T) (u : Tree T) : False := by
  obtain ⟨_, r, k⟩ := ((Conv.red x).symm.trans (.red y)).join
  cases n.fixed r
  cases u.normal k
  exact g u

theorem fixed {U : Term} (g : Cover request U) : U = request := by
  have a : NF supply := .lam .var .var
  have x : Bare param := .prod .var (.prod .sort .sort)
  have b : Bare core := .prod (.prod .sort .sort) (.app (.app .var .var) (.app .var .sort))
  cases g with
  | app u v =>
    obtain ⟨_, _, rfl, i, j⟩ := Root.fromLam (Cover.reduction u)
    cases x.fixed i
    cases b.fixed j
    cases a.frozen (Cover.reduction v)
    rfl
  | atApp r t =>
    rw [sub_id] at r
    exact (notTree (simple 0) (by intro k; cases k with | node _ h => cases h) takes r t).elim
  | useArg u h _ _ =>
    cases x.fixed (Cover.reduction u)
    have y := h.closed (fun _ => var 0)
    cases y
  | call k =>
    cases k with
    | pi _ l =>
      cases l with
      | atApp r t =>
        have c : Bare (result 0 s) := .app .var (.app .var .sort)
        exact (notTree c (by intro k; cases k) (.app .beta .refl) r t).elim
      | app f _ =>
        cases f with
        | atApp r t =>
          exact (notTree (b := var 1) .var (by intro k; cases k) .beta r t).elim
        | app h _ =>
          cases h with
          | keep p => cases p
          | atVar r t => obtain ⟨_, _, rfl, _⟩ := Root.fromLam r; cases t

theorem noChain {U : Term} (p : Chain request U) : U = request := by
  generalize h : request = m at p
  induction p with
  | one g => cases h; exact fixed g
  | trans _ _ i j => exact (j (h.trans (i h).symm)).trans (i h)

end FrontierResearch.AppliedHole
