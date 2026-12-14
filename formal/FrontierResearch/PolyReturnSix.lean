import FrontierResearch.PolyReturnSpine

namespace FrontierResearch.PolyReturn
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Tel Supply)
open FreshApplied (Fresh)
open Delay (advance)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e p q s t : S}
  {A B C L X Y T E f g b c a d m n z : Tm S} {σ : Nat → Tm S} {j k l : Nat}

open NormalTelescope (abs)
open ClosedReturn (Data run test runInst)
open DependentDomain (fixed twoLambdas sixEq Apart Barrier Shortage)

theorem secondAbs (n : NF (abs Z E)) (d : Supply P Z [] σ)
    (h : 2 ≤ Z.length → ∀ {A B b}, abs Z E = lam A (lam B b) →
      Accept P e [] (σ (Z.length - 2)) (dev (B.inst (σ (Z.length - 1))))) :
    Second P e Z σ (abs Z E) := by
  intro l X m q
  obtain ⟨A, B, b, e⟩ := twoLambdas l E
  have y := h l e
  rw [e] at q n
  cases n with
  | lam _ v =>
    change (dev (lam B b)).inst (dev (σ (Z.length - 1))) = lam X m at q
    rw [fixed v, fixed (d.nf _ (by omega))] at q
    cases q
    exact y

theorem six (w : Fresh P e) (v : Supply P Z [] σ) (d : Data P e L (run Z σ) a)
    (h : Second P e Z σ a) : R P [] (advance 6 (test e L (lam L (run Z σ)) a)) (sort e) := by
  rw [sixEq w.base d]
  have t := d.twice.1
  rw [runInst] at t
  exact (twice w d.right v h t).normal .sort

def MissSecond (P : Spec S) (e : S) (Z : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :=
  2 ≤ Z.length ∧ ∃ A B b D m C s p,
    abs Z E = lam A (lam B b) ∧
    (∃ X y, σ (Z.length - 1) = lam X y) ∧ Demand.Uses 0 B ∧
    σ (Z.length - 2) = lam D m ∧ NF D ∧ R P [D] m C ∧ R P [] (pi D C) (sort p) ∧
    let T := dev (B.inst (σ (Z.length - 1)))
    R P [] T (sort s) ∧ Conv (pi D C) T ∧ (¬ NF T) ∧
      ¬ Simple e T ∧ (¬ Accept P e [] (σ (Z.length - 2)) T) ∧ Apart P [] (σ (Z.length - 2)) T ∧
      (Barrier T ∨ Shortage P [] T)

theorem sixMiss (w : Fresh P e) (z : Tel P Z) (v : Supply P Z [] σ)
    (d : Data P e L (run Z σ) (abs Z E))
    (n : ¬ R P [] (Delay.advance 6 (test e L (lam L (run Z σ)) (abs Z E))) (sort e)) :
    MissSecond P e Z σ E := by
  obtain ⟨l, A, B, b, D, m, C, s, p, k, first, useB, eq, nd, bm, pr, a, c, bad, _, apart, f⟩ :=
    DependentDomain.sixMiss w.base z v d n
  have x : R P [] (σ (Z.length - 2)) (pi D C) := by rw [eq]; exact .abs bm pr
  have h : ¬ Accept P e [] (σ (Z.length - 2)) (dev (B.inst (σ (Z.length - 1)))) := by
    intro u
    apply n
    apply six w v d
    apply secondAbs d.right v
    intro _ X Y m g
    cases k.symm.trans g
    exact u
  exact ⟨l, A, B, b, D, m, C, s, p, k, first, useB, eq, nd, bm, pr, a, c, bad,
    fun j => h (.inl (j.fits x c)), h, apart, f⟩

end FrontierResearch.PolyReturn
