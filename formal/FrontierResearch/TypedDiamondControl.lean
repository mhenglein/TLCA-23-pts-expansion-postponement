import FrontierResearch.TypedDiamondTest

namespace FrontierResearch.TypedDiamond.Control
open Tm Regular ContextInput Erasing Universal
open HeadCall (CanType)

def A := erase e
def H := checker none A e
def c (t : Term) := pi H t
def S := c (top A (var 0) e)
def X := c (left A (var 0) e)
def Y := c (right A (var 0) e)
def W := c (bottom (var 0) e)

private theorem literal {Γ : List Term} {T : Term} (d : R Ω Γ e T) : ∃ s, T = sort s := by
  generalize eq : e = m at d
  induction d with
  | ax => exact ⟨_,rfl⟩
  | @wk _ m _ _ _ _ _ i _ =>
    cases m with
    | sort =>
      cases eq
      obtain ⟨_,rfl⟩ := i rfl
      exact ⟨_,rfl⟩
    | _ => cases eq
  | reduce _ _ r i =>
    obtain ⟨_,rfl⟩ := i eq
    exact ⟨_,r.fromSort⟩
  | conv bad => cases bad
  | _ => cases eq

/-- The written annotation A reduces to the actual argument type e.
    No reduct of the argument itself can have A as an R type. -/
theorem mismatch : Red A e ∧ ¬ ∃ Z, Red e Z ∧ R Ω [H] Z A := by
  refine ⟨.beta,?_⟩
  rintro ⟨_,p,k⟩
  cases p.fromSort
  obtain ⟨_,l⟩ := literal k
  cases l

theorem exampleDiamond : Diamond S X Y W :=
  close (raw A (var 0) e) [H]

theorem inhabited : Three [] S X Y ∧ R Ω [] W e := by
  have d : R Ω [] e e := .ax trivial
  have u : R Ω [] A e := accept d
  have w : R Ω [] (pi A e) e := .prod u (.wk d u) trivial
  have v : R Ω [] H e := prepare ContextForce.rules w
  have k : R Ω [H] (var 0) H := .start v
  have y := Has.wk d v
  have x : R Ω [H] A e := .wk u v
  have b : R Ω [A,H] (var 0) e := .reduce rfl (.start x) .beta
  have g := three (A := A) (B := e) (p := none) k b (.wk w v) y .beta
  have j : R Ω [H] (app (var 0) e) (pi e e) :=
    .app (B := pi e e) (.reduce rfl k (.pi .beta .refl)) y
  have z : R Ω [H] (bottom (var 0) e) e := .app (B := e) j y
  exact ⟨⟨Erasing.close g.source,Erasing.close g.first,Erasing.close g.second⟩,
    Erasing.close z⟩

theorem incomparable : (¬ Red X Y) ∧ (¬ Red Y X) ∧ Meet X Y := by
  refine ⟨fun r => ?_,fun r => ?_,
    ⟨_,exampleDiamond.first.red,exampleDiamond.second.red,_,inhabited.2⟩⟩
  · obtain ⟨_,_,eq,_,l⟩ := (exampleDiamond.least r .refl).pi_inv
    cases eq
    obtain ⟨_,_,j,_,p⟩ := ContextForce.rigid l
    cases j
    cases p.fromSort
  · obtain ⟨_,_,eq,_,l⟩ := r.pi_inv
    cases eq
    obtain ⟨_,_,j,_,_⟩ := ContextForce.rigid l
    cases j

/-- Without the upper typings, even a closed diamond of this shape
    may have no R-typable common reduct. -/
def bad := app e e

theorem untyped :
    Diamond (c (top A bad e)) (c (left A bad e)) (c (right A bad e)) (c (bottom bad e)) ∧
    ¬ Meet (c (left A bad e)) (c (right A bad e)) := by
  have h := close (raw A bad e) [H]
  refine ⟨h,fun v => ?_⟩
  obtain ⟨_,l,_,z⟩ := (meet h).mp v
  obtain ⟨_,_,rfl,_,r⟩ := l.pi_inv
  obtain ⟨_,_,rfl,_,p⟩ := ContextForce.rigid r
  obtain ⟨_,j⟩ := codomain z
  obtain ⟨_,_,_,f,_⟩ := Pair.appInv j
  obtain ⟨_,_,u,_,k⟩ := Root.fromApp (a := e) (f := e) p
  cases u.fromSort
  rcases k with rfl | ⟨_,_,q,_⟩
  · obtain ⟨_,_,m,_⟩ := Pair.appInv f
    obtain ⟨_,q⟩ := literal m
    cases q
  · cases q

end FrontierResearch.TypedDiamond.Control
