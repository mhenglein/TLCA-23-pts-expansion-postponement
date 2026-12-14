import FrontierResearch.DependentReadLate

namespace FrontierResearch.DependentRead
open Tm Regular
open NormalTelescope (prod)
open BareResult (Bare)
open NormalReturn (arr)
open ExtraArgument.Fixed (NF)
open Uniqueness (piParts)
open FreshApplied (Fresh)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e t : S} {A B X Y : Tm S}
  {v a b c f g h r w x y z : Tm S} {ρ ψ : Nat → Nat} {i j k : Nat} {path : Address}

def value : List (Tm Unit) := [var 0, sort ()]

theorem valueInputs : Inputs Delay.P value :=
  .cons (.cons .nil (.ax FreshApplied.star.ax) .sort (functional Reflection.oneSort.1 _))
    (.start (.ax FreshApplied.star.ax)) .var (functional Reflection.oneSort.1 _)

theorem valueFamily :
    Family Delay.P () (prod value (arr (record () value) (var 1))) :=
  indexed FreshApplied.star valueInputs (.succ .zero)

def argsOf (e : S) := [arr (var 0) (sort e), sort e]
def cod (e : S) := arr (record e (argsOf e)) (sort e)
def inner (e : S) := pi (arr (var 0) (sort e)) (cod e)
def testType (e : S) := pi (sort e) (inner e)

theorem testInputs (w : Fresh P e) : Inputs P (argsOf e) := by
  have x := Has.start (P := P) (k := .only) (.ax w.ax)
  exact .cons (.cons .nil (.ax w.ax) .sort (ending w .last))
    (.prod x (.wk ((valid x).sorts w.ax) x) (w.rule _))
    (.prod .var .sort) (ending w (.prod .last))

theorem testFamily (w : Fresh P e) : Family P e (testType e) :=
  constant w (testInputs w)

theorem testBare (w : Fresh P e) : Bare (testType e) :=
  bareProd (testInputs w) (.prod (bareRecord (testInputs w) e) .sort)

theorem uses (e : S) : Follows (.left .test) (cod e) :=
  ⟨_, .refl, .left (recordTip e (by exact Nat.zero_lt_succ _ : 0 < (argsOf e).length))⟩

theorem dependent (h : Follows path B) : ¬ Conv (pi A B) (arr X Y) := by
  intro c
  obtain ⟨_, r, t⟩ := h.conv (piParts c).2
  exact t.diff (ρ := id) (ψ := fun i => Nat.succ (Nat.pred i)) (by decide)
    (Thin.through r (by rw [ren_ren, ren_ren]; rfl))

theorem firstTip (e : S) : PolyReturn.Follows [false, false] (inner e) :=
  ⟨_, .refl, .left (.left .here)⟩

theorem noInner (v : PolyReturn.Scheme P e X) (h : Conv (inner e) X) : False := by
  cases v with
  | param | base =>
    obtain ⟨_, j, k⟩ := h.join
    obtain ⟨_, _, rfl, _⟩ := j.pi_inv
    first | cases Bare.var.fixed k | cases k.fromSort
  | all =>
    have t := NF.sort.down (piParts h).1
    obtain ⟨_, _, eq, _⟩ := t.pi_inv
    cases eq
  | arrow => exact dependent (uses _) h

theorem noPoly (v : PolyReturn.Scheme P e X) (h : Conv (testType e) X) : False := by
  cases v with
  | param | base =>
    obtain ⟨_, j, k⟩ := h.join
    obtain ⟨_, _, rfl, _⟩ := j.pi_inv
    first | cases Bare.var.fixed k | cases k.fromSort
  | all v => exact noInner v (piParts h).2
  | arrow => exact (firstTip _).dependent h

theorem separate (c : Conv (app f a) (testType e)) :
    ¬ PolyReturn.Accept P e Γ (lam A b) (app f a) := by
  rintro (⟨_, v, j, _⟩ | g | ⟨_, _, j, _⟩)
  · exact noPoly v.tree (c.symm.trans j)
  · exact g.elim (PolyReturn.unseen (firstTip _) c) (PolyReturn.apart (firstTip _) c)
  · have y := NF.sort.down (piParts (c.symm.trans j)).1.symm
    obtain ⟨_, _, eq, _⟩ := y.pi_inv
    cases eq

def actual (e : S) := lam (sort e) (lam (arr (var 0) (sort e))
  (lam (record e (argsOf e)) (sort e)))

theorem actualTyped (w : Fresh P e) : R P [] (actual e) (testType e) := by
  have t := formed w (testFamily w)
  obtain ⟨_, h⟩ := codomain t
  obtain ⟨_, y⟩ := codomain h
  obtain ⟨_, z⟩ := codomain y
  exact .abs (.abs (.abs ((valid z).sorts w.ax) y) h) t

theorem newAt (w : Fresh P e) (c : Conv (app f a) (testType e)) :
    Accept P e [] (actual e) (app f a) ∧
      ¬ PolyReturn.Accept P e [] (actual e) (app f a) :=
  ⟨.inl ⟨_, testFamily w, c, actualTyped w⟩, separate c⟩

end FrontierResearch.DependentRead
