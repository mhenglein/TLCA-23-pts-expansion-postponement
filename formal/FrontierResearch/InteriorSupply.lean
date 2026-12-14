import FrontierResearch.DomainDescentCheck

namespace FrontierResearch.InteriorSupply
open Tm Regular
open NormalTelescope (Rules Tel Supply prod closed closeProd wrap)
open NormalReturn (arr)
open SingleChange (SomeSort)
open ActualIdentity (copy hvar uvar useAt)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p t : S} {X T E : Tm S}
  {u v a d f g h m n r w x y z : Tm S} {σ : Nat → Tm S} {j k : Nat}

/-- The declaration and the normal application used at a position
    of the C096 route. -/
def side (Z : List (Tm S)) (E m : Tm S) := arr (prod Z E) (prod Z m)

def probe (e : S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) :=
  wrap e (useAt Z Γ σ (hvar Γ))

theorem principal (r : Rules P e) (z : Tel P Z) (y : R P Z E (sort e))
    (x : R P Z m (sort e))
    (u : R P (Γ ++ [prod Z E, side Z E m]) (useAt Z Γ σ (hvar Γ)) T) :
    Red (m.sub σ) T := by
  have p := closeProd r z x
  have a := SingleChange.arrow r (closeProd r z y) p
  refine SingleChange.feeds Z σ ?_ u
  intro X g
  rw [closed p]
  obtain ⟨_, _, f, _, t⟩ := Pair.appInv g
  obtain ⟨_, _, eq, _, v⟩ := (Pair.varInv f (SingleChange.entry a Γ _)).pi_inv
  cases eq
  have j := v.sub (Tm.single (uvar Γ))
  rw [← inst, inst_ren_succ] at j
  exact j.trans t

theorem typeAt (r : Rules P e) (z : Tel P Z) (y : R P Z E (sort e))
    (x : R P Z m (sort e)) (d : Supply P Z Γ σ) :
    R P (Γ ++ [prod Z E, side Z E m]) (useAt Z Γ σ (hvar Γ)) (m.sub σ) := by
  have p := closeProd r z x
  have a := closeProd r z y
  have w := ActualIdentity.supplyLonger d (SingleChange.pairValid r a p)
  have g := w.valid.vars (SingleChange.entry (SingleChange.arrow r a p) Γ (prod Z E))
  have j := Has.app g (w.valid.vars (ActualIdentity.uLookup a Γ _))
  rw [inst_ren_succ] at j
  exact w.use p j

theorem probeAt (r : Rules P e) (z : Tel P Z) (y : R P Z E (sort e))
    (x : R P Z m (sort e)) (d : Supply P Z Γ σ) (j : Red (copy Z E) m) :
    Recover P (Γ ++ [prod Z E, side Z E m]) (probe e Z Γ σ) ↔ SomeSort P Γ (m.sub σ) := by
  constructor
  · intro g
    obtain ⟨_, _, _, t, u, v⟩ := ContextForce.sortedBody r.ax g
    have n := d.normal (f := app (hvar Γ) (uvar Γ)) (.app .var .var
      (by intro _ _ h; cases h)) (by intro _ _ h; cases h)
    cases n.1.frozen t
    exact SingleChange.dropOlder r (ActualIdentity.instanceSorted r z y d) (j.sub σ)
      ⟨_, _, principal r z y x u, v⟩
  · rintro ⟨_, _, k, g⟩
    have u := Has.reduce rfl (typeAt r z y x d) k
    have t := SingleChange.longer (valid u) g
    exact ⟨_, .refl, _, .abs (.wk u ((valid u).sorts r.ax)) (NormalTelescope.dummySort r t)⟩

end FrontierResearch.InteriorSupply
