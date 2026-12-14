import FrontierResearch.ActualIdentityCut

namespace FrontierResearch.ActualIdentity
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Rules Tel prod closedRen closeProd closeAbs)
open NormalReturn (arr)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p : S} {T m A f g E : Tm S}
  {i : Nat} {q : Tm S} {b a : Tm S} {n : Nat} {F G : Tm S → Prop}

theorem Route.map (j : Route F n m b) (f : Tm S → Tm S)
    (g : ∀ {t}, F t → G (f t)) (i : ∀ {t u}, Cut t u → Cut (f t) (f u))
    (x : ∀ {t}, NF t → NF (f t)) : Route G n (f m) (f b) := by
  induction j with
  | done a k => exact .done (g a) (x k)
  | step a h _ l => exact .step (g a) (i h) l

theorem applyLast (x : R P Γ A (sort p)) (u : R P Γ f (pi A T)) :
    R P (A :: Γ) (app (sh f) (var 0)) T := by
  have j := Has.app (Has.wk u x) (Has.start x)
  rw [ContextStep.cancel] at j
  exact j

theorem last (x : R P Γ A (sort p)) (u : R P (A :: Γ) b T)
    (j : Route (fun f => R P Γ f (pi A T)) n m (lam A b)) :
    Route (fun f => R P (A :: Γ) f T) (n+1) (app (sh m) (var 0)) b := by
  induction n generalizing m with
  | zero =>
    cases j with
    | done w v =>
      cases v with
      | lam l k =>
        refine .step (applyLast x w) ?_ (.done u k)
        have q := Cut.root (i := 0) (l.ren Nat.succ) (k.ren (Tm.under Nat.succ))
        rw [ContextStep.cancel] at q
        exact q
  | succ n i =>
    cases j with
    | step w h y => exact .step (applyLast x w) (.left (h.ren _) .var) (i y)

theorem copied (r : Rules P e) (z : Tel P Z) (x : R P Z E T)
    (t : R P Z T (sort e)) (v : NF E) :
    Route (fun f => R P Z f T) Z.length (copy Z E) E := by
  induction z generalizing E T with
  | nil => exact .done x v
  | @cons Z A s w a p i =>
    have u := Has.prod p t (r.rule _)
    have j := Has.abs x u
    have k := last p x (i j u (.lam a v))
    have g := closeAbs r w j u
    unfold copy sh at k
    rw [NormalTelescope.feedRen, closedRen g] at k
    exact k

theorem packed (r : Rules P e) (z : Tel P Z)
    (j : Route (fun a => R P Z a (sort e)) n m b) :
    Route (fun a => R P [] a (sort e)) n (prod Z m) (prod Z b) := by
  induction z generalizing m b with
  | nil => exact j
  | cons w a p i => exact i (j.map (pi _) (fun d => .prod p d (r.rule _))
      (fun h => .right a h) (fun v => .pi a v))

theorem route (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (v : NF E) :
    Route (fun a => R P [] a (sort e)) Z.length (old Z E)
      (arr (prod Z E) (prod Z E)) := by
  have q := packed r z (copied r z x (z.valid.sorts r.ax) v)
  have n := z.normalProd v
  exact q.map (arr (prod Z E)) (fun h => SingleChange.arrow r (closeProd r z x) h)
    (fun k => .right n (k.ren _)) (fun w => .pi n (w.ren _))

end FrontierResearch.ActualIdentity
