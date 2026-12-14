import FrontierResearch.PenultimateRealize

namespace FrontierResearch.Penultimate
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel seven Blocks dummy dummySort checkSorted checkNF genericSeven
  arrSub check checkSub)
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p : S} {W E : Tm S}
  {u d n r w x z : Tm S} {σ τ : Nat → Tm S} {k : Nat}

def endWith (Γ : List (Tm S)) (W S₀ : Tm S) (e : S) :=
  sh (check e S₀) :: W :: Γ
def large (Z : List (Tm S)) (e : S) :=
  endWith (source Z e) (dummy e (spine Z)) (spine Z) e
def target (Γ Z : List (Tm S)) (σ : Nat → Tm S) (e : S) :=
  endWith Γ (right Z σ e) (applied Z σ (seven e)) e

theorem extendTel (r : Rules P e) (z : Tel P Z) (n : NF E) (x : R P Z E (sort e)) :
    Tel P (endWith Z (dummy e E) E e) :=
  .cons (.cons z (.pi .sort (n.ren _)) (dummySort r x))
    ((checkNF e n).ren _) (.wk (checkSorted r x) (dummySort r x))

theorem largeTel (r : Rules P e) (z : Tel P Z) : Tel P (large Z e) :=
  extendTel r (sourceTel r z) (spineNormal z) (spineTyped r z)

theorem largeTyped (r : Rules P e) (z : Tel P Z) :
    R P (large Z e) (seven e) (sort e) := genericSeven r (spineTyped r z)

theorem two (r : Rules P e) (d : Blocks P Z Γ τ) (w : R P Γ W (sort e))
    (x : R P Γ (E.sub τ) (sort e)) (k : Conv W (dummy e (E.sub τ))) :
    Blocks P (endWith Z (dummy e E) E e) (endWith Γ W (E.sub τ) e) (lift (lift τ)) := by
  refine .more (.more d w ?_) (.wk (checkSorted r x) w) ?_
  · unfold dummy; rw [arrSub]; exact k
  · unfold sh
    rw [sub_ren_succ, checkSub]
    exact .red .refl

theorem enlarge (r : Rules P e) (d : Blocks P (source Z e) Γ τ)
    (p : Pairing P Γ Z σ e) (u : (spine Z).sub τ = applied Z σ (seven e)) :
    Blocks P (large Z e) (target Γ Z σ e) (lift (lift τ)) := by
  unfold large target
  rw [← u]
  apply two r d p.actual
  · rw [u]; exact p.first
  · rw [u]
    exact (Conv.red p.snd.red).trans (.symm (.red p.step))

end FrontierResearch.Penultimate
