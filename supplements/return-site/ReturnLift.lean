import FrontierResearch.DomainDescentEdge

namespace FrontierResearch.ReturnSite
open Tm Regular
open ContextStep (sh underOne)
open HeadCall (CanType Recover)
open NormalTelescope (Rules)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q s : S}
  {A B T U V L a b c m n z : Tm S}

/- A beta redex can be made sorted by using the body only as a sort
   witness.  A fresh variable carrying the original product then retains
   the unsorted return as a rigid application. -/
theorem elevate (r : Rules P e) (l : R P Γ A (sort p))
    (x : R P (A :: Γ) b (sort e)) (a₁ : R P Γ a V) (d : Red A V)
    (no : ¬ Recover P Γ (b.inst a)) :
    ∃ (Δ : List (Tm S)) (L U z : Tm S),
      R P Δ L (sort e) ∧ Red L U ∧ R P Δ z U ∧ ¬ Recover P Δ U ∧
        (∀ ⦃v T s⦄, Red z v → R P Δ v T → R P Δ T (sort s) → False) := by
  have se : R P (A :: Γ) (sort e) (sort e) := (valid x).sorts r.ax
  have gs : R P Γ (pi A b) (sort e) := .prod l x (r.rule p)
  have lf : R P Γ (lam A b) (pi A (sort e)) := by
    exact .abs x (.prod l se (r.rule p))
  refine ⟨pi A b :: Γ, app (lam (sh A) (underOne b)) (sh a),
    (underOne b).inst (sh a), app (var 0) (sh a), ?_, .beta, ?_, ?_, ?_⟩
  · have f : R P (pi A b :: Γ) (lam (sh A) (underOne b))
        (pi (sh V) (sort e)) := by
      have g := (show R P (pi A b :: Γ) (lam (sh A) (underOne b))
        (pi (sh A) (sort e)) from .wk lf gs)
      exact .reduce rfl g (.pi (d.ren Nat.succ) .refl)
    exact .app f (.wk a₁ gs)
  · have f : R P (pi A b :: Γ) (var 0) (pi (sh V) (underOne b)) := by
      have g : R P (pi A b :: Γ) (var 0) ((pi A b).ren Nat.succ) := .start gs
      exact .reduce rfl g (.pi (d.ren Nat.succ) .refl)
    exact .app f (.wk a₁ gs)
  · intro h
    apply no
    exact ContextForce.drop (valid gs) (by
      simpa only [Tm.ren_inst] using h)
  · intro v T s rv hv hs
    obtain ⟨q, rfl, qa⟩ := ContextForce.spine (i := 0) (a := sh a) rv
    obtain ⟨X, Y, f, g, ty⟩ := Pair.appInv hv
    obtain ⟨X', Y', eq, da, db⟩ := (Pair.varInv f (.zero)).pi_inv
    have eqY : Y = Y' := (Tm.pi.inj eq).2
    cases eqY
    have body : Red ((underOne b).inst (sh a)) (Y.inst q) := by
      exact (db.sub (single (sh a))).trans (Root.arg Y qa)
    have hrec : Recover P (pi A b :: Γ) ((underOne b).inst (sh a)) :=
      ⟨T, body.trans ty, _, hs⟩
    exact no (ContextForce.drop (valid gs) (by
      simpa only [Tm.ren_inst] using hrec))

end FrontierResearch.ReturnSite
