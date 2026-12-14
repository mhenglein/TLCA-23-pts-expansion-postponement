import FrontierResearch.PolyReturnChain

namespace FrontierResearch.PolyReturn
open Tm Regular
open SingleChange (SomeSort)
open TwoActual (Input)
open ClosedReturn (Lost)
open FreshApplied (Fresh)
open Delay (advance)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p t : S}
  {A B Y T U E g b c a d m z : Tm S} {σ : Nat → Tm S} {k l lo : Nat}

open NormalTelescope (tail finish)
open NormalLoss (PrefixSorted)
open TwoActual (sample Six)

def Fits (P : Spec S) (e : S) (Γ : List (Tm S)) (a A : Tm S) :=
  ∃ B, Family P e B ∧ Conv A B ∧ R P Γ a B

def Simple (e : S) (A : Tm S) := ∃ B, Tree e 0 B ∧ Conv A B

theorem Simple.fits (u : Simple e A) (d : R P Γ a T) (c : Conv T A) : Fits P e Γ a A := by
  obtain ⟨_, v, g⟩ := u
  exact ⟨_, v.family P, g, .reduce rfl d (v.normal.down (c.trans g))⟩

theorem Fits.through (x : Fits P e Γ a A) (c : Conv A T) : Fits P e Γ a T := by
  obtain ⟨_, v, g, y⟩ := x
  exact ⟨_, v, c.symm.trans g, y⟩

theorem Fits.replace (x : Fits P e Γ a A) (w : Fresh P e) (d : R P (A :: Γ) m T) :
    ∃ U, Red (T.inst a) U ∧ R P Γ (m.inst a) U := by
  obtain ⟨_, v, g, y⟩ := x
  exact PolyReturn.replace w v g y d

theorem fixedAbsent (w : Fresh P e) (h : SingleChange.Change P Γ A Y b) :
    ¬ Simple e A := by
  rintro ⟨_, v, c⟩
  obtain ⟨_, y⟩ := h.after
  obtain ⟨_, g⟩ := h.before
  obtain ⟨_, x⟩ := codomain g
  obtain ⟨_, k, t⟩ := move w (v.family P) c (v.normal.down (h.compatible.symm.trans c)) y x
  rw [k.fromSort] at t
  exact h.no .refl _ t

theorem last (w : Fresh P e) (v : Input P e (A :: Z) E σ) (p : PrefixSorted P A E σ)
    (x : Fits P e [] (σ 0) (A.sub (tail σ))) : SomeSort P [] (E.sub σ) := by
  obtain ⟨_, _, _, _, l, g, _, z, _⟩ := NormalLoss.extract v p
  obtain ⟨_, r, u⟩ := (x.through (.red l)).replace w z
  rw [r.fromSort] at u
  have k := g.sub (single (σ 0))
  rw [← inst, finish] at k
  exact ⟨_, _, k, u⟩

theorem lastSix (w : Fresh P e) (v : Input P e (A :: Z) E σ) (p : PrefixSorted P A E σ)
    (h : Simple e (A.sub (tail σ))) (lo : Nat) :
    R P [] (advance 6 (sample e lo (A :: Z) E σ)) (sort e) := by
  obtain ⟨_, y, k⟩ := v.args.get .zero
  rw [sub_ren] at k
  exact (v.atSix lo).mpr (last w v p (h.fits y k))

theorem boundary (w : Fresh P e) (h : ¬ Six P e lo) :
    ∃ A Z E σ, Input P e (A :: Z) E σ ∧ PrefixSorted P A E σ ∧ Lost P [] (E.sub σ) ∧
      ¬ Fits P e [] (σ 0) (A.sub (tail σ)) ∧ ¬ Simple e (A.sub (tail σ)) := by
  obtain ⟨_, _, _, _, v, p, l⟩ := NormalLoss.boundary w.base h
  have t := TwoActual.noSort.mp l
  exact ⟨_, _, _, _, v, p, l, fun x => t (last w v p x),
    fun k => t ((v.atSix lo).mp (lastSix w v p k lo))⟩

end FrontierResearch.PolyReturn
