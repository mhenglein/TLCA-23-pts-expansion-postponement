import FrontierResearch.NormalLossPrefix

namespace FrontierResearch.NormalLoss
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Tel lifted dummy)
open TwoActual (Input top)
open ClosedReturn (identity Lost)
open PrincipalSupply (question WN)
open Delay (advance)
open DependentDomain (fixed)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e p : S} {A E g b d n : Tm S}
  {σ τ : Nat → Tm S} {i k l : Nat}

theorem shortPlug (v : Input P e (A :: Z) E σ) :
    (short e Z A E).sub (lifted (A :: Z) (Tm.single (identity e))) =
      app (sh (hide e A E (identity e))) (var 0) := by
  let τ := Tm.single (identity e)
  have u := ActualIdentity.bound (inputPrefix v).typed τ
  rw [sub] at u
  rw [short, sub, lifted, sh, sub_ren_succ, hideSub, sub,
    TwoActual.through Z τ (ClosedReturn.fixed v.rules).2.2.2 rfl,
    (Tm.pi.inj u).1, (Tm.pi.inj u).2]
  rfl

theorem expose (n : NF A) (w : NF E) (e : S) :
    advance 2 (app (sh (hide e A E (identity e))) (var 0)) =
      app (sh (lam A (dummy e E))) (var 0) := by
  let D := dummy e E
  have d : NF D := .pi .sort (w.ren _)
  have k : dev (hide e A E (identity e)) =
      app (ActualIdentity.ident (pi A (sort e))) (lam A D) := by
    change app (ActualIdentity.ident (dev (pi A (sort e)))) (dev (lam A D)) = _
    rw [fixed (.pi n .sort), fixed (.lam n d)]
  have b : dev (app (ActualIdentity.ident (pi A (sort e))) (lam A D)) = lam A D := by
    change dev (lam A D) = _
    exact fixed (.lam n d)
  rw [advance, sh, NormalReturn.devApp (by intro _ _ eq; cases eq),
    Development.renames, k, advance, NormalReturn.devApp (by intro _ _ eq; cases eq),
    Development.renames, b, fixed (NF.var (i := 0)), advance]
  rfl

theorem shortDev (n : NF A) (w : NF E) (e : S) :
    advance 3 (app (sh (hide e A E (identity e))) (var 0)) = dummy e E := by
  have d : NF (dummy e E) := .pi .sort (w.ren _)
  rw [show 3 = 2+1 from rfl, Budget.compose, expose n w]
  change (dev ((dummy e E).ren (under Nat.succ))).inst (var 0) = _
  rw [fixed (d.ren _), ContextStep.cancel]

theorem four (v : Input P e (A :: Z) E σ) (p : PrefixSorted P A E σ) :
    advance 4 (top e (openQ e (A :: Z) (short e Z A E) σ)) =
      question e (A :: Z) (dummy e E) σ := by
  rw [advance, top, dev, fixed (shortSeed v p).norm, fixed (ClosedReturn.fixed v.rules).2.1,
    plug v (shortFormal v).1, shortPlug v, iterate v]
  cases v.tel with
  | cons _ n _ => rw [shortDev n v.normal]

theorem shortLoss (v : Input P e (A :: Z) E σ) (p : PrefixSorted P A E σ)
    (l : Lost P [] (E.sub σ)) :
    WN (top e (openQ e (A :: Z) (short e Z A E) σ)) ∧
      Lost P [] (advance 4 (top e (openQ e (A :: Z) (short e Z A E) σ))) := by
  have g := inputDummy v
  refine ⟨⟨_, Budget.later (Nat.zero_le 4) (top e (openQ e (A :: Z) (short e Z A E) σ)), ?_⟩, ?_⟩
  · rw [four v p]; exact PrincipalSupply.questionNF g
  · rw [four v p, TwoActual.noSort]
    intro h
    have d := recover g g.typed h
    rw [dummy, NormalTelescope.arrSub] at d
    exact TwoActual.noSort.mp l (SingleChange.stripDummy (e := e) Tel.nil.valid d)

end FrontierResearch.NormalLoss
