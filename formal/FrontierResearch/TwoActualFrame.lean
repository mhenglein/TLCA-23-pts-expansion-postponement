import FrontierResearch.TwoActualSuffix

namespace FrontierResearch.TwoActual
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
open NormalTelescope (Rules Supply prod feed closed closeProd closeAbs)
open NormalReturn (arr)
open ClosedReturn (identity)
open SingleChange (tag)
open ActualIdentity (ident)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p q : S}
  {Y T I E f g a d m n : Tm S} {σ τ : Nat → Tm S} {j lo : Nat}

open DependentDomain (fixed)

def box (e : S) (lo : Nat) (Y I m : Tm S) :=
  pi (pi Y (tag e I m)) (shell e lo)

theorem boxSub (r : Rules P e) (y : R P [] Y (sort e)) (lo : Nat)
    (I m : Tm S) (τ : Nat → Tm S) :
    (box e lo Y I m).sub τ = box e lo Y (I.sub (lift τ)) (m.sub (lift τ)) := by
  unfold box
  rw [sub, sub, closed y, ActualIdentity.tagSub, closed (finish r lo).1]

theorem boxDev (r : Rules P e) (y : NF Y) (lo : Nat) (I m : Tm S) :
    dev (box e lo Y I m) = box e lo Y (dev I) (dev m) := by
  unfold box
  rw [dev, dev, fixed y, fixed (finish r lo).2]
  simp only [tag, NormalTelescope.check, arr, NormalTelescope.wrap, sh,
    Development.renames, dev]

theorem boxRed (p : Red I T) (q : Red m n) :
    Red (box e lo Y I m) (box e lo Y T n) :=
  .pi (.pi .refl (.pi (.pi (.pi .refl (p.ren _)) .refl)
    (.app .refl ((Red.lam .refl (q.ren Nat.succ)).ren _)))) .refl

theorem feedDev (d : Supply P Z Γ σ) (n : NonLam f) :
    dev (feed Z σ f) = feed Z σ (dev f) := by
  induction Z generalizing σ with
  | nil => rfl
  | cons _ _ j =>
    rw [feed, NormalReturn.devApp (ActualIdentity.noLam _ _ n), j d.older,
      fixed (d.nf 0 (Nat.zero_lt_succ _))]
    rfl

theorem Input.data (v : Input P e Z E σ) (lo : Nat) :
    ClosedReturn.Data P e (domain e Z E) (run e Z E) (TwoActual.fn e lo Z E σ) := by
  obtain ⟨g, x⟩ := ClosedReturn.runTyped v.rules v.pair v.supply
  obtain ⟨a, n⟩ := v.content lo
  have y := v.pair.valid.sorts v.rules.ax
  exact ⟨closeProd v.rules v.pair y, g, closeAbs v.rules v.pair a y, x, v.pair.normalAbs n⟩

def delayed (e : S) (Z : List (Tm S)) (E : Tm S) :=
  app (ident (prod Z (sort e))) (NormalTelescope.abs Z E)

def stage (e : S) (Z : List (Tm S)) (E : Tm S) (σ : Nat → Tm S) :=
  feed Z σ (delayed e Z E)

def call (Z : List (Tm S)) (E : Tm S) (σ : Nat → Tm S) :=
  feed Z σ (app (ident (prod Z E)) (var 0))

theorem Input.passDev (v : Input P e Z E σ) :
    dev (pass e Z E (identity e)) = delayed e Z E := by
  change app (ident (dev (prod Z (sort e)))) (dev (NormalTelescope.abs Z E)) = _
  rw [fixed (v.tel.normalProd .sort), fixed (v.tel.normalAbs v.normal)]
  rfl

end FrontierResearch.TwoActual
