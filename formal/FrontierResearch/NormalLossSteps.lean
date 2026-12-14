import FrontierResearch.NormalLossFrame

namespace FrontierResearch.NormalLoss
open Tm Regular
open NormalTelescope (Tel Supply lifted prod feed anywhere check)
open NormalReturn (arr)
open TwoActual (Input stage pass feedEq)
open ClosedReturn (identity)
open PrincipalSupply (question)
open Delay (advance)
open ActualIdentity (Cut Route copy)
open DependentDomain (fixed)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e t : S} {X E f g b a d m n z : Tm S}
  {σ τ : Nat → Tm S} {i j k : Nat}

theorem cutDev (j : Cut m b) : dev m = b := by
  induction j with
  | root _ w => rw [dev, fixed w]; rfl
  | left h w i => rw [NormalReturn.devApp h.nonLam, i, fixed w]
  | right n _ i => rw [dev, fixed n, i]

theorem follow {J : Tm S → Prop} (r : Route J k m b) : advance k m = b := by
  induction r with
  | done => rfl
  | step _ j _ i => rw [advance, cutDev j, i]

theorem copied (v : Input P e Z E σ) :
    Route (fun a => R P Z a (sort e)) Z.length (copy Z E) E :=
  ActualIdentity.copied v.rules v.tel v.typed (v.tel.valid.sorts v.rules.ax) v.normal

theorem prodDev (z : Tel P Z) (X : Tm S) : dev (prod Z X) = prod Z (dev X) := by
  induction z generalizing X with
  | nil => rfl
  | cons _ n _ i => rw [prod, i, dev, fixed n, prod]

theorem questionDev (v : Input P e Z E σ) (X : Tm S) :
    dev (question e Z X σ) = question e Z (dev X) σ := by
  change dev (pi _ (pi _ (body e Z σ))) = _
  rw [dev, dev, fixed (bodyNF v), prodDev v.tel, prodDev v.tel]
  simp only [check, arr, Development.renames, dev]
  rfl

theorem iterate (v : Input P e Z E σ) (X : Tm S) (k : Nat) :
    advance k (question e Z X σ) = question e Z (advance k X) σ := by
  induction k generalizing X with
  | zero => rfl
  | succ k i => rw [advance, questionDev v, i, advance]

def first (e : S) (Z : List (Tm S)) (E : Tm S) :=
  feed Z var (pass e Z E (identity e))

theorem atVariables (v : Input P e Z E σ) (f : R P [] m (prod Z (sort e))) :
    R P Z (feed Z var m) (sort e) := by
  have d : Supply P Z Z var := by simpa using SingleChange.variables v.tel.valid Tel.nil.valid
  exact d.use v.base (anywhere f v.tel.valid)

theorem firstTyped (v : Input P e Z E σ) : R P Z (first e Z E) (sort e) :=
  atVariables v (v.atVar (ClosedReturn.fixed v.rules).2.2.2)

theorem secondTyped (v : Input P e Z E σ) : R P Z (stage e Z E var) (sort e) := by
  have t := Has.app (ActualIdentity.identity v.rules v.base) v.fn
  rw [inst_ren_succ] at t
  exact atVariables v t

theorem initial (v : Input P e Z E σ) :
    (source e Z E σ).inst (identity e) = question e Z (first e Z E) σ := by
  rw [source, plug v (fullTyped v)]
  let τ := Tm.single (identity e)
  have b := (ClosedReturn.fixed v.rules).2.2.2
  have g : ∀ i, i < Z.length → (var i).sub (lifted Z τ) = var i :=
    fun _ k => ActualIdentity.keep _ _ k
  rw [full, NormalTelescope.feedSub, v.passSub, sub, TwoActual.through Z τ b rfl, feedEq g]
  rfl

end FrontierResearch.NormalLoss
