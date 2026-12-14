import FrontierResearch.PrincipalSupplyNormal

namespace FrontierResearch.PrincipalSupply
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Tel prod feed dummy wrap closedRen)
open NormalReturn (arr)
open SingleChange (SomeSort)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e p q t : S} {T E g b a d m : Tm S}
  {σ : Nat → Tm S} {ρ : Nat → Nat} {k l : Nat}

open TwoActual (Input)
open HeadCall (CanType)

def spine (Z : List (Tm S)) (σ : Nat → Tm S) := feed Z σ (var 0)
def request (e : S) (Z : List (Tm S)) (E : Tm S) (σ : Nat → Tm S) :=
  lam (prod Z E) (wrap e (spine Z σ))

theorem inputSpine (v : Input P e Z E σ) :
    R P [prod Z E] (spine Z σ) (E.sub σ) := by
  have d := ActualIdentity.supplyLonger v.args (Tel.nil.valid.extend v.y)
  have g := Has.start v.y
  rw [closedRen v.y] at g
  exact d.use v.y g

theorem ordinary (v : Input P e Z E σ) :
    D P [] (E.sub σ) (sort e) :=
  transport (Subject.sound v.typed) (v.args.ordinary v.tel)

theorem ordinaryClosed (d : D P [] m T) (ρ : Nat → Nat) : m.ren ρ = m := by
  rw [ren_as_sub, NormalTelescope.scope d _ var (by intro _ h; cases h), sub_id]

theorem requestNormal (v : Input P e Z E σ) : NF (request e Z E σ) :=
  .lam (v.tel.normalProd v.normal) (.lam .sort ((v.args.neutral 0).1.ren _))

theorem requestTyped (v : Input P e Z E σ) :
    D P [] (request e Z E σ) (arr (prod Z E) (dummy e (E.sub σ))) := by
  have u := Subject.sound v.y
  have y := ordinary v
  have b := Has.prod (Has.ax v.rules.ax) (.wk y (.ax v.rules.ax)) (v.rules.rule _)
  have p := Has.prod u (Has.wk b u) (v.rules.rule _)
  have t := Has.wk b u
  rw [ordinaryClosed b] at t
  rw [ordinaryClosed b] at p
  unfold arr
  change D P [] _ (pi (prod Z E) ((pi (sort e) ((E.sub σ).ren Nat.succ)).ren Nat.succ))
  rw [ordinaryClosed b]
  exact .abs (.abs (.wk (Subject.sound (inputSpine v)) ((valid u).extend u |>.sorts v.rules.ax))
    t) p

theorem fromSpine (v : Input P e Z E σ)
    (d : R P [prod Z E] (spine Z σ) T) (k : R P [prod Z E] T (sort p)) :
    SomeSort P [] (E.sub σ) := by
  have l : Lookup [prod Z E] 0 (prod Z E) := by
    have a : Lookup [prod Z E] 0 (sh (prod Z E)) := .zero
    rwa [sh, closedRen v.y] at a
  have h := NormalTelescope.principalClosed v.y l d
  have g : Red (sh (E.sub σ)) T := by rw [sh, ordinaryClosed (ordinary v)]; exact h
  obtain ⟨_, h, q⟩ := NormalTelescope.strip Tel.nil.valid g k
  exact ⟨_, _, h, q⟩

theorem fromWrap (v : Input P e Z E σ) (x : CanType P [prod Z E] (wrap e (spine Z σ))) :
    SomeSort P [] (E.sub σ) := by
  obtain ⟨_, _, _, h, b, u⟩ := ContextForce.sortedBody (m := spine Z σ) v.rules.ax
    ⟨_, .refl, x⟩
  cases (v.args.neutral 0).1.frozen h
  exact fromSpine v b u

theorem fromRequest (v : Input P e Z E σ) (x : CanType P [] (request e Z E σ)) :
    SomeSort P [] (E.sub σ) := by
  obtain ⟨_, d⟩ := x
  obtain ⟨_, _, _, b, _⟩ := Repair.generation d
  exact fromWrap v ⟨_, b⟩

end FrontierResearch.PrincipalSupply
