import FrontierResearch.FixedPredicateParameters

namespace FrontierResearch.FixedPredicate
open Tm Regular
open NormalTelescope (Rules dummy anywhere dummySort)
open ClosedReturn (Lost)
open SingleChange (Trial packClosed arrow longer)
open ActualIdentity (ident)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p t : S} {A C Y g b d z : Tm S}
  {i l : Nat}

structure Frame (P : Spec S) (e : S) (A Y C : Tm S) : Prop where
  left : R P [] A (sort e)
  right : R P [] Y (sort e)
  compatible : Conv A Y
  body : ∃ p, R P [A] C (sort p)

theorem source (r : Rules P e) (t : Trial P e) :
    ∃ A Y C, Frame P e A Y C ∧ Lost P [Y] C := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, l, _, _, i, w, _, _, _, b⟩ := t
  obtain ⟨_, x⟩ := b.before
  exact ⟨_, _, _, ⟨arrow r l (packClosed r (dummySort r i)), arrow r l (packClosed r w),
    b.compatible, codomain x⟩, b.no⟩

def family (e : S) (A C : Tm S) := lam A (dummy e C)
def sectionTy (e : S) (A C : Tm S) := plain A (family e A C)
def exposed (e : S) (A C : Tm S) := delayed A (family e A C)
def mask (A C : Tm S) := C.inst (app (ident A) (var 0))

theorem Frame.pred (v : Frame P e A Y C) (r : Rules P e) :
    R P [] (family e A C) (predTy e A) := by
  obtain ⟨_, g⟩ := v.body
  exact .abs (dummySort r g) (predForm r v.left)

theorem Frame.section (v : Frame P e A Y C) (r : Rules P e) :
    R P [] (sectionTy e A C) (sort e) :=
  (predUse r v.left (v.pred r)).1

theorem Frame.validAt (v : Frame P e A Y C) (g : Valid P .only Δ) :
    Valid P .only (Y :: Δ) :=
  g.extend (anywhere v.right g)

theorem Frame.masked (v : Frame P e A Y C) (r : Rules P e) (g : Valid P .only Δ) :
    ∃ p, R P (Y :: Δ) (mask A C) (sort p) := by
  have h := v.validAt g
  have z := h.vars (SingleChange.firstVar v.right Δ)
  have d := delayId r (anywhere v.left h) z v.compatible.symm
  obtain ⟨_, x⟩ := v.body
  have y := anywhere v.left h
  have u : R P (A :: Y :: Δ) C _ := longer (Γ := [A]) (Δ := Y :: Δ) (h.extend y) x
  exact ⟨_, instantiate u d⟩

end FrontierResearch.FixedPredicate
