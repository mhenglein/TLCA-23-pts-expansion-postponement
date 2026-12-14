import FrontierResearch.TwoActualFrame

namespace FrontierResearch.TwoActual
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (prod feed closed closedRen)
open ClosedReturn (identity)
open ActualIdentity (ident)
open Delay (advance)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e t : S} {E f d n : Tm S}
  {σ τ : Nat → Tm S} {lo : Nat}

open DependentDomain (fixed)

theorem Input.feedSub (v : Input P e Z E σ) (f : Tm S) (τ : Nat → Tm S) :
    (feed Z σ f).sub τ = feed Z σ (f.sub τ) :=
  ActualIdentity.feedBound v.args f τ

theorem Input.passOne (v : Input P e Z E σ) (lo : Nat) :
    (TwoActual.content e lo Z E σ).sub (lift (Tm.single (identity e))) =
    box e lo (prod Z E) (feed Z σ (pass e Z E (identity e)))
      (feed Z σ (app (var 1) (var 0))) := by
  change (box e lo (prod Z E) (feed Z σ (pass e Z E (var 2)))
    (feed Z σ (app (var 1) (var 0)))).sub _ = _
  rw [boxSub v.rules v.y, v.feedSub,
    v.feedSub, v.passSub]
  change box _ _ _ (feed Z σ (pass e Z E (sh (sh (identity e))))) _ = _
  have d := (ClosedReturn.fixed v.rules).2.2.2
  rw [sh, sh, closedRen d, closedRen d]
  rfl

theorem Input.advanceBody (v : Input P e Z E σ) (lo : Nat) :
    dev ((TwoActual.content e lo Z E σ).sub (lift (Tm.single (identity e)))) =
    box e lo (prod Z E) (stage e Z E σ) (feed Z σ (app (var 1) (var 0))) := by
  have n := (v.args.normal (f := app (var 1) (var 0))
    (.app .var .var (by intro _ _ eq; cases eq)) (by intro _ _ eq; cases eq)).1
  rw [v.passOne, boxDev v.rules (v.tel.normalProd v.normal), fixed n,
    feedDev v.args (by intro _ _ eq; cases eq), v.passDev]
  rfl

theorem Input.initial (v : Input P e Z E σ) : R P [] (stage e Z E σ) (sort e) := by
  have t := Has.app (ActualIdentity.identity v.rules v.base) v.fn
  rw [inst_ren_succ] at t
  exact v.args.use v.base t

theorem Input.ends (v : Input P e Z E σ) : Red (stage e Z E σ) (E.sub σ) := by
  have h := NormalTelescope.beta Z σ E
  rw [closed v.fn] at h
  exact (NormalTelescope.feedRed Z σ .beta).trans h

theorem Input.passTwo (v : Input P e Z E σ) (lo : Nat) :
    (dev ((TwoActual.content e lo Z E σ).sub (lift (Tm.single (identity e))))).inst
      (ident (prod Z E)) =
    box e lo (prod Z E) (stage e Z E σ) (call Z E σ) := by
  rw [v.advanceBody, inst, boxSub v.rules v.y, closed v.initial,
    v.feedSub]
  change box _ _ _ _ (feed Z σ (app (sh (ident (prod Z E))) (var 0))) = _
  rw [sh, closedRen v.id]
  rfl

theorem Input.six (v : Input P e Z E σ) (lo : Nat) :
    advance 6 (sample e lo Z E σ) = box e lo (prod Z E) (stage e Z E σ) (call Z E σ) := by
  have h := v.data lo
  unfold run at h
  rw [sample, run, DependentDomain.sixEq v.rules h]
  change dev (app ((dev (lam (second e Z E) (TwoActual.content e lo Z E σ))).inst
    (dev (identity e))) (dev (ident (prod Z E)))) = _
  rw [fixed (ClosedReturn.fixed v.rules).2.1,
    fixed (show NF (ident (prod Z E)) from .lam (v.tel.normalProd v.normal) .var),
    dev, fixed v.decl.2, fixed (v.content lo).2]
  change (dev ((TwoActual.content e lo Z E σ).sub (lift (Tm.single (identity e))))).inst
    (dev (ident (prod Z E))) = _
  rw [fixed (show NF (ident (prod Z E)) from .lam (v.tel.normalProd v.normal) .var)]
  exact v.passTwo lo

end FrontierResearch.TwoActual
