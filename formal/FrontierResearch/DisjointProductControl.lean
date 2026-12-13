import FrontierResearch.DisjointProductSides
import FrontierResearch.TypedDiamondControl

namespace FrontierResearch.DisjointProduct.Control
open Tm Regular ContextStep ContextInput Erasing Universal
open TypedDiamond.Control (A H)

def G := before A (var 0)
def J := after A (var 0)
def C := body A (var 0) e
def S := pi H (top G C)
def X := pi H (first G J C)
def Y := pi H (second G C)
def W := pi H (bottom J C)

/-- The two selected calls have exact variable inputs. The saved
    call at e inside C still cannot use the written domain A. -/
theorem inhabited :
    Exact [H] A (var 0) ∧ Exact [H] G C ∧ TypedDiamond.Three [] S X Y ∧
    R Ω [] W e ∧ ¬ ∃ Z, Red e Z ∧ R Ω [H] Z A := by
  have d : R Ω [] e e := .ax trivial
  have u : R Ω [] A e := accept d
  have w : R Ω [] (pi A e) e := .prod u (.wk d u) trivial
  have v : R Ω [] H e := prepare ContextForce.rules w
  have k : R Ω [H] (var 0) (checker none A e) := .start v
  have y := Has.wk d v
  have x : R Ω [H] A e := .wk u v
  have b : R Ω [A,H] (var 0) e := .reduce rfl (.start x) .beta
  have f : R Ω [H] (lam A (var 0)) (pi A e) := .abs b (.wk w v)
  obtain ⟨g,j⟩ := formations ContextForce.rules x k f b
  have t := build k f g y .beta
  have z : R Ω [H] (TypedDiamond.bottom (var 0) e) e := by
    have q : R Ω [H] (app (var 0) e) (pi e e) :=
      .app (B := pi e e) (.reduce rfl k (.pi .beta .refl)) y
    exact .app (B := e) q y
  have r := rebuild j (useBefore k f g y .beta).2 y .beta ⟨_,.refl,_,z⟩
  exact ⟨exactDomain g,exactBody g t,three g j (one A (var 0)) t,
    Erasing.close (T := pi J C) (.prod j r trivial),TypedDiamond.Control.mismatch.2⟩

theorem incomparable : (¬ Red X Y) ∧ (¬ Red Y X) ∧ TypedDiamond.Meet X Y := by
  have d := TypedDiamond.close (square (one A (var 0)) C) [H]
  refine ⟨fun r => ?_,fun r => ?_,⟨_,d.first.red,d.second.red,_,inhabited.2.2.2.1⟩⟩
  · obtain ⟨_,_,eq,_,p⟩ := r.pi_inv
    cases eq
    obtain ⟨_,_,eq,q,_⟩ := p.pi_inv
    cases eq
    obtain ⟨_,_,eq,_,l⟩ := q.pi_inv
    cases eq
    obtain ⟨_,_,eq,_,v⟩ := ContextForce.rigid l
    cases eq
    have k := v.preserve (Q := fun z => z = var 0) (by rintro _ _ rfl h; cases h; rfl) rfl
    cases k
  · obtain ⟨_,_,eq,_,p⟩ := r.pi_inv
    cases eq
    obtain ⟨_,_,eq,_,q⟩ := p.pi_inv
    cases eq
    obtain ⟨_,_,eq,_,_⟩ := q.pi_inv
    cases eq

end FrontierResearch.DisjointProduct.Control
