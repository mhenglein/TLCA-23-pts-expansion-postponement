import FrontierResearch.WrappedCalls.Occurrence

namespace FrontierResearch.WrappedCalls.Provenance
open Tm Supply Regular Uniqueness HeadFrame
universe u
variable {S : Type u} {X Y A B T L U b a : Tm S} {P : Spec S} {Γ : List (Tm S)}
  {i j : Nat}

def arrow (Y : Tm S) := pi Y (Y.ren Nat.succ)

theorem identityType (g : D P Γ (ident Y) T) : Conv T (arrow Y) := by
  cases view g with
  | abs d _ c =>
    cases view d with
    | varAt l p =>
      cases l
      exact c.symm.trans (piCod _ p.symm)

/-- At the actual supplying redex, irrespective of the final assigned type. -/
theorem receiver (g : D P Γ (app (lam L b) (ident Y)) T) :
    Conv L (arrow Y) ∧ ∃ B, D P (L :: Γ) b B := by
  cases view g with
  | app f a _ =>
    cases view f with
    | abs d _ c =>
      exact ⟨(piParts c).1.trans (identityType a),_,d⟩

/-- The invariant on the older lookup survives any number of binders,
    including the binder of h itself. -/
theorem older (l : Lookup Γ j U) (c : Conv U (arrow Y)) (L : Tm S) :
    Lookup (L :: Γ) (j+1) (U.ren Nat.succ) ∧
      Conv (U.ren Nat.succ) (arrow (Y.ren Nat.succ)) := by
  have p := Spines.convRen c Nat.succ
  simp only [arrow, ren, ren_ren] at p ⊢
  exact ⟨.succ l,p⟩

private theorem product (h : Conv T (pi A B)) : Ready T := by
  obtain ⟨_,t,d⟩ := h.join
  obtain ⟨_,_,rfl,_⟩ := d.pi_inv
  exact readyOf (WeakHead.standard t)

/-- Before doing the substitution, the type of u equates its domain
    and its instantiated result at h. Each is convertible to Y, even
    in a nonfunctional system. X and Y here are read at the call site. -/
theorem before (g : D P Γ (app (app (var j) (var i)) a) T) (l : Lookup Γ j U)
    (u : Conv U (arrow Y)) (h : Lookup Γ i X) :
    Conv X Y ∧ Ready X ∧ Ready Y := by
  cases view g with
  | app f _ _ =>
    cases view f with
    | @app _ _ D E _ v x q =>
      have c : Conv (pi D E) (arrow Y) := by
        cases view v with
        | varAt k d =>
          cases lookupEq k l
          exact d.symm.trans u
      obtain ⟨e,w⟩ := piParts c
      have z := convSub w (single (var i))
      rw [← inst, ← inst, inst_ren_succ] at z
      cases view x with
      | varAt k d =>
        cases lookupEq k h
        have r := d.trans e
        have p := z.symm.trans q
        exact ⟨r,product (r.trans p),product p⟩

end FrontierResearch.WrappedCalls.Provenance
