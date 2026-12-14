import FrontierResearch.NormalLoss

namespace FrontierResearch.NormalLoss
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Tel prod dummy wrap dummySort closeProd closedRen anywhere check
  checkSorted)
open SingleChange (SomeSort)
open TwoActual (Input)
open PrincipalSupply (question spine)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e p q t : S}
  {X T U E f g b c a d m z : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

theorem recover (v : Input P e Z E σ) (u : R P Z X (sort e))
    (d : SomeSort P [] (question e Z X σ)) : SomeSort P [] (X.sub σ) := by
  have y := closeProd v.rules v.tel u
  have w := Tel.nil.valid.extend y
  have a := anywhere (closeProd v.rules v.tel (checkSorted v.rules u)) w
  obtain ⟨_, _, j, h⟩ := SingleChange.unpackClosed (w.extend a) (T := body e Z σ) d
  cases (bodyNF v).frozen j
  obtain ⟨_, _, _, t, _⟩ := Pair.appInv h
  have g := Thin.drop w t (m := wrap e (spine Z σ)) .refl
  rw [Thin.lower] at g
  obtain ⟨_, _, _, i, b, z⟩ := ContextForce.sortedBody (m := spine Z σ) v.rules.ax
    ⟨_, .refl, _, g⟩
  cases (v.args.neutral 0).1.frozen i
  have l : Lookup [prod Z X] 0 (prod Z X) := by
    have l' : Lookup [prod Z X] 0 (sh (prod Z X)) := .zero
    rwa [sh, closedRen y] at l'
  have p := NormalTelescope.principalClosed y l b
  have f := transport (Subject.sound u) (v.args.ordinary v.tel)
  rw [← PrincipalSupply.ordinaryClosed f Nat.succ] at p
  obtain ⟨_, r, q⟩ := NormalTelescope.strip Tel.nil.valid p z
  exact ⟨_, _, r, q⟩

theorem frame (v : Input P e Z E σ) (u : R P Z X (sort e)) :
    R P [] (question e Z X σ) (sort e) ↔ SomeSort P [] (X.sub σ) := by
  refine ⟨fun h => recover v u ⟨_, _, .refl, h⟩, ?_⟩
  rintro ⟨U, _, k, y⟩
  have f := closeProd v.rules v.tel u
  have g := closeProd v.rules v.tel (checkSorted v.rules u)
  have w := anywhere g (Tel.nil.valid.extend f)
  have d := ActualIdentity.supplyLonger v.args (Tel.nil.valid.extend f |>.extend w)
  have a := Has.start w
  rw [closedRen g] at a
  have b := d.use g a
  rw [NormalTelescope.checkSub] at b
  have j := dummySort v.rules y
  have l := Has.start f
  rw [closedRen f] at l
  have r := (ActualIdentity.supplyLonger v.args (valid l)).use f l
  have t : R P [prod Z X] (wrap e (spine Z σ)) (dummy e U) :=
    .abs (.wk (.reduce rfl r k) ((valid w).sorts v.rules.ax)) (anywhere j (valid w))
  have c := Has.wk t w
  rw [closedRen j] at c
  have p : Red (check e (X.sub σ)) (check e U) := .pi (.pi .refl (k.ren _)) .refl
  exact .prod f (.prod w (.app (.reduce rfl b p) c)
    (v.rules.rule _)) (v.rules.rule _)

end FrontierResearch.NormalLoss
