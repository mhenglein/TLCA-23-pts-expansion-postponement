import FrontierResearch.PolyReturnBoundary

namespace FrontierResearch.PolyReturn
open Tm Regular
open NormalTelescope (Tel Supply)
open SingleChange (SomeSort)
open FreshApplied (Fresh)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p t : S}
  {A X T U V W E f b c a d m z : Tm S} {σ : Nat → Tm S} {i k l : Nat}

open NormalTelescope (Blocks seven)
open SortArgument (five)
open VisibleArgument (Obstruction Accepts)

/-- Mixed exclusions for the first lost call, allowing earlier
    criteria at other positions of the same telescope. -/
def Accept (P : Spec S) (e : S) (Γ : List (Tm S)) (a A : Tm S) :=
  Fits P e Γ a A ∨ Accepts P Γ a A ∨
    ∃ i T, Conv A (FreshApplied.family e i) ∧ R P Γ a T ∧ Conv T A

theorem Accept.replace (v : Accept P e Γ a A) (w : Fresh P e) (r : Red A X)
    (d : R P (X :: Γ) m T) : ∃ U, Red (T.inst a) U ∧ R P Γ (m.inst a) U := by
  rcases v with f | f | ⟨_, _, c, y, k⟩
  · exact (f.through (.red r)).replace w d
  · exact f.replace r d
  · exact FreshApplied.replace w ((Conv.red r).symm.trans c)
      (k.trans (.red r)).symm y d

theorem missed (w : Fresh P e) (h : Obstruction P Γ a A b) :
    ¬ Accept P e Γ a A ∧ ¬ Simple e A := by
  obtain ⟨_, _, _, _, _, l, _, k, x, _, y, bad⟩ := h
  have no : ¬ Accept P e Γ a A := by
    intro z
    obtain ⟨_, _, t⟩ := z.replace w l y
    exact bad ⟨_, .refl, _, t⟩
  exact ⟨no, fun u => no (.inl (u.fits x (Conv.red (l.trans k)).symm))⟩

theorem mixed (w : Fresh P e) (z : Tel P Z) (d : Supply P Z Γ σ) (x : R P Z E (sort e))
    (v : ∀ {i T}, Lookup Z i T → Accept P e Γ (σ i) (T.sub σ)) :
    SomeSort P Γ (E.sub σ) := by
  apply Classical.byContradiction
  intro k
  obtain ⟨_, _, _, _, p, _, _, _, h⟩ := VisibleArgument.specialize w.base z x d (SingleChange.lost k)
  exact (missed w h).1 (v p.lookup)

theorem allImages (d : Supply P Z Γ σ)
    (v : ∀ {i T}, Lookup Z i T → Simple e (T.sub σ) ∨ R P Γ (σ i) (T.sub σ)) :
    Images P e Z Γ σ := by
  refine ⟨d.valid, ?_⟩
  intro i T l
  rcases v l with u|u
  · obtain ⟨_, y, k⟩ := d.get l
    obtain ⟨_, f, c, t⟩ := u.fits y k
    exact ⟨_, f.trace c, t⟩
  · exact ⟨_, .same, u⟩

theorem sevenKeeps (w : Fresh P e) (d : Blocks P Z (V :: W :: Γ) σ)
    (x : R P Z (seven e) (sort e))
    (v : ∀ {i T}, Lookup Z i T → Simple e (T.sub σ) ∨ R P (V :: W :: Γ) (σ i) (T.sub σ)) :
    R P (V :: W :: Γ) (seven e) (sort e) := by
  have y := (substitute w x (allImages d.supply v)).sort
  rwa [NormalTelescope.sevenFixed d] at y

theorem fiveKeeps (w : Fresh P e) (d : Blocks P Z (W :: Γ) σ)
    (x : R P Z (five e) T)
    (v : ∀ {i T}, Lookup Z i T → Simple e (T.sub σ) ∨ R P (W :: Γ) (σ i) (T.sub σ)) :
    ∃ U, Red (T.sub σ) U ∧ R P (W :: Γ) (five e) U := by
  have y := (substitute w x (allImages d.supply v)).finish
  rwa [NormalTelescope.fiveFixed d] at y

end FrontierResearch.PolyReturn
