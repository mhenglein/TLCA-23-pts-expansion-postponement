import FrontierResearch.InteriorSupplyFinal

namespace FrontierResearch.Penultimate
open Tm Regular
open NormalTelescope (Rules Tel Supply prod feed closed closeProd abs closeAbs)
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e s t : S} {A E : Tm S}
  {v a d n r x y z : Tm S} {σ : Nat → Tm S} {i l : Nat}

def source (Z : List (Tm S)) (e : S) := Z ++ [prod Z (sort e)]
def spine (Z : List (Tm S)) := feed Z var (var Z.length)
def applied (Z : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) := feed Z σ (abs Z E)

theorem addOld (z : Tel P Z) (n : NF A) (x : R P [] A (sort s)) :
    Tel P (Z ++ [A]) := by
  induction z with
  | nil => exact .cons .nil n x
  | cons _ v y i => exact .cons i v (SingleChange.longer i.valid y)

theorem sourceTel (r : Rules P e) (z : Tel P Z) : Tel P (source Z e) :=
  addOld z (z.normalProd .sort) (closeProd r z (z.valid.sorts r.ax))

theorem spineTyped (r : Rules P e) (z : Tel P Z) : R P (source Z e) (spine Z) (sort e) := by
  have a := closeProd r z (z.valid.sorts r.ax)
  have l := SingleChange.beforeVars a (SingleChange.firstVar a []) Z
  have d := SingleChange.variables z.valid (Tel.nil.valid.extend a)
  exact d.use a (d.valid.vars l)

theorem spineNormal (z : Tel P Z) : NF (spine Z) :=
  ((SingleChange.variables z.valid Tel.nil.valid).neutral Z.length).1

theorem appliedTyped (r : Rules P e) (z : Tel P Z) (d : Supply P Z Γ σ)
    (x : R P Z E (sort e)) : R P Γ (applied Z σ E) (sort e) :=
  d.use (closeProd r z (z.valid.sorts r.ax))
    (NormalTelescope.anywhere (closeAbs r z x (z.valid.sorts r.ax)) d.valid)

theorem appliedHead (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (σ : Nat → Tm S) :
    TwinStream.Head (applied Z σ E) (E.sub σ) := by
  have t := NormalTelescope.headFeed Z σ E
  rw [closed (closeAbs r z x (z.valid.sorts r.ax))] at t
  exact t

end FrontierResearch.Penultimate
