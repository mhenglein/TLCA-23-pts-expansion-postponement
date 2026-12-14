import FrontierResearch.PrincipalSupplyInput

namespace FrontierResearch.PrincipalSupply
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Tel prod dummy wrap dummySort closeProd closedRen anywhere)
open NormalReturn (arr)
open SingleChange (SomeSort)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e p t : S} {U E g b a d m : Tm S}
  {σ : Nat → Tm S} {j k l lo : Nat}

open TwoActual (Input)
open NormalTelescope (check checkSorted checkNF)
open HeadCall (CanType)

def question (e : S) (Z : List (Tm S)) (E : Tm S) (σ : Nat → Tm S) :=
  pi (prod Z E) (pi (prod Z (check e E))
    (app (spine Z σ) (sh (wrap e (spine Z σ)))))

theorem questionNF (v : Input P e Z E σ) : NF (question e Z E σ) :=
  .pi (v.tel.normalProd v.normal) (.pi (v.tel.normalProd (checkNF e v.normal))
    (.app (v.args.neutral 0).1 ((NF.lam NF.sort ((v.args.neutral 0).1.ren _)).ren _)
      (v.args.neutral 0).2))

theorem questionD (v : Input P e Z E σ) : D P [] (question e Z E σ) (sort e) := by
  have y := v.y
  have k := closeProd v.rules v.tel (checkSorted v.rules v.typed)
  have w := anywhere k (Tel.nil.valid.extend y)
  have d := ActualIdentity.supplyLonger v.args (Tel.nil.valid.extend y |>.extend w)
  have a := Has.start w
  rw [closedRen k] at a
  have b := d.use k a
  rw [NormalTelescope.checkSub] at b
  have g := Subject.sound y
  have j := Has.prod (Has.ax v.rules.ax) (.wk (ordinary v) (.ax v.rules.ax)) (v.rules.rule _)
  have p := Has.wk j g
  rw [ordinaryClosed j] at p
  have h : D P [prod Z E] (wrap e (spine Z σ)) (dummy e (E.sub σ)) :=
    .abs (.wk (Subject.sound (inputSpine v)) ((valid g).extend g |>.sorts v.rules.ax)) p
  have u := Has.wk h (Subject.sound w)
  rw [dummy, arr, ordinaryClosed j] at u
  exact .prod g (.prod (Subject.sound w) (.app (Subject.sound b) u)
    (v.rules.rule _)) (v.rules.rule _)

theorem fromQuestion (v : Input P e Z E σ) (h : CanType P [] (question e Z E σ)) :
    SomeSort P [] (E.sub σ) := by
  obtain ⟨_, x⟩ := h
  obtain ⟨_, j⟩ := codomain x
  obtain ⟨_, l⟩ := codomain j
  obtain ⟨_, _, _, t, _⟩ := Pair.appInv l
  have g := Thin.drop (Tel.nil.valid.extend v.y) t (m := wrap e (spine Z σ)) .refl
  rw [Thin.lower] at g
  exact fromWrap v ⟨_, g⟩

theorem pointwise (v : Input P e Z E σ) (lo : Nat) :
    R P [] (Delay.advance 6 (TwoActual.sample e lo Z E σ)) (sort e) ↔
    CanType P [] (request e Z E σ) := by
  rw [v.atSix lo]
  refine ⟨?_, fromRequest v⟩
  rintro ⟨U, _, k, y⟩
  have d := dummySort v.rules y
  have a := (valid v.y).extend v.y
  have h := anywhere d a
  exact ⟨_, .abs (.abs (.wk (.reduce rfl (inputSpine v) k) (a.sorts v.rules.ax)) h)
    (.prod v.y h (v.rules.rule _))⟩

theorem pointwiseSort (v : Input P e Z E σ) (lo : Nat) :
    R P [] (Delay.advance 6 (TwoActual.sample e lo Z E σ)) (sort e) ↔
    R P [] (question e Z E σ) (sort e) := by
  rw [v.atSix lo]
  refine ⟨?_, fun h => fromQuestion v ⟨_, h⟩⟩
  rintro ⟨U, _, k, y⟩
  have g := closeProd v.rules v.tel (checkSorted v.rules v.typed)
  have w := anywhere g (Tel.nil.valid.extend v.y)
  have d := ActualIdentity.supplyLonger v.args (Tel.nil.valid.extend v.y |>.extend w)
  have a := Has.start w
  rw [closedRen g] at a
  have b := d.use g a
  rw [NormalTelescope.checkSub] at b
  have j := dummySort v.rules y
  have t : R P [prod Z E] (wrap e (spine Z σ)) (dummy e U) :=
    .abs (.wk (.reduce rfl (inputSpine v) k) ((valid w).sorts v.rules.ax)) (anywhere j (valid w))
  have u := Has.wk t w
  rw [closedRen j] at u
  have p : Red (check e (E.sub σ)) (check e U) := .pi (.pi .refl (k.ren _)) .refl
  exact .prod v.y (.prod w (.app (.reduce rfl b p) u)
    (v.rules.rule _)) (v.rules.rule _)

end FrontierResearch.PrincipalSupply
