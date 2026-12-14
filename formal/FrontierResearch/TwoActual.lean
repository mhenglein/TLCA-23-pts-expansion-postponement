import FrontierResearch.ActualIdentityFinal
import FrontierResearch.DependentDomainSix

namespace FrontierResearch.TwoActual
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open NormalTelescope (Rules Tel Supply prod feed closeProd closeAbs anywhere)
open NormalReturn (arr)
open ClosedReturn (H identity)
open ActualIdentity (ident)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e t : S} {Y E f d m n : Tm S}
  {σ : Nat → Tm S} {i j : Nat}

/-- The inner supply is unrestricted in length. The outer supply
    constructed from it will have exactly two entries. -/
structure Input (P : Spec S) (e : S) (Z : List (Tm S)) (E : Tm S) (σ : Nat → Tm S) : Prop where
  rules : Rules P e
  tel : Tel P Z
  typed : R P Z E (sort e)
  normal : NF E
  args : Supply P Z [] σ

def pass (e : S) (Z : List (Tm S)) (E x : Tm S) :=
  app (app x (prod Z (sort e))) (NormalTelescope.abs Z E)

def bridge (e : S) (Z : List (Tm S)) (E : Tm S) :=
  prod Z (feed Z var (pass e Z E (var Z.length)))

def second (e : S) (Z : List (Tm S)) (E : Tm S) :=
  arr (prod Z E) (bridge e Z E)

def pair (e : S) (Z : List (Tm S)) (E : Tm S) := [second e Z E, H e]

def args (e : S) (Y : Tm S) : Nat → Tm S
  | 0 => ident Y
  | 1 => identity e
  | i+2 => var i

theorem Input.base (v : Input P e Z E σ) : R P [] (prod Z (sort e)) (sort e) :=
  closeProd v.rules v.tel (v.tel.valid.sorts v.rules.ax)

theorem Input.fn (v : Input P e Z E σ) :
    R P [] (NormalTelescope.abs Z E) (prod Z (sort e)) :=
  closeAbs v.rules v.tel v.typed (v.tel.valid.sorts v.rules.ax)

theorem Input.y (v : Input P e Z E σ) : R P [] (prod Z E) (sort e) :=
  closeProd v.rules v.tel v.typed

theorem Input.h (v : Input P e Z E σ) : R P [] (H e) (sort e) :=
  (ClosedReturn.fixed v.rules).2.2.1

theorem Input.atVar (v : Input P e Z E σ) (j : R P Γ m (H e)) :
    R P Γ (pass e Z E m) (prod Z (sort e)) :=
  ClosedReturn.applyId j (anywhere v.base (valid j)) (anywhere v.fn (valid j))

theorem Input.nfPass (v : Input P e Z E σ) (i : Nat) :
    NF (pass e Z E (var i)) ∧ NonLam (pass e Z E (var i)) :=
  ⟨.app (.app .var (v.tel.normalProd .sort) (by intro _ _ eq; cases eq))
    (v.tel.normalAbs v.normal) (by intro _ _ eq; cases eq), by intro _ _ eq; cases eq⟩

theorem Input.link (v : Input P e Z E σ) :
    R P [H e] (bridge e Z E) (sort e) ∧ NF (bridge e Z E) := by
  have d := SingleChange.variables v.tel.valid (Tel.nil.valid.extend v.h)
  have x : Lookup (Z ++ [H e]) Z.length (H e) :=
    SingleChange.beforeVars v.h (SingleChange.firstVar v.h []) Z
  have t := d.use v.base (v.atVar (d.valid.vars x))
  obtain ⟨n, f⟩ := v.nfPass Z.length
  exact ⟨SingleChange.pack v.rules v.tel.valid t, v.tel.normalProd (d.normal n f).1⟩

theorem Input.decl (v : Input P e Z E σ) :
    R P [H e] (second e Z E) (sort e) ∧ NF (second e Z E) := by
  have y := anywhere v.y (valid v.link.1)
  exact ⟨.prod y (.wk v.link.1 y) (v.rules.rule _),
    .pi (v.tel.normalProd v.normal) (v.link.2.ren _)⟩

theorem Input.pair (v : Input P e Z E σ) : Tel P (pair e Z E) :=
  .cons (.cons .nil (ClosedReturn.fixed v.rules).1 v.h) v.decl.2 v.decl.1

end FrontierResearch.TwoActual
