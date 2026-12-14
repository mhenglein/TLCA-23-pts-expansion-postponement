import FrontierResearch.FixedPredicate

namespace FrontierResearch.FixedPredicate
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules applyConv)
open NormalReturn (arr)
open ActualIdentity (ident)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p t : S} {A B F b c a m n z : Tm S}

theorem arrowTy (r : Rules P e) (x : R P Γ A (sort e)) (y : R P Γ B (sort e)) :
    R P Γ (arr A B) (sort e) :=
  .prod x (.wk y x) (r.rule _)

theorem idTy (r : Rules P e) (x : R P Γ A (sort e)) :
    R P Γ (ident A) (arr A A) := .abs (.start x) (arrowTy r x x)

theorem predForm (r : Rules P e) (x : R P Γ A (sort e)) :
    R P Γ (predTy e A) (sort e) :=
  arrowTy r x ((valid x).sorts r.ax)

theorem predUse (r : Rules P e) (x : R P Γ A (sort e)) (y : R P Γ F (predTy e A)) :
    R P Γ (plain A F) (sort e) ∧ R P Γ (delayed A F) (sort e) := by
  have p : R P (A :: Γ) (sh F) (pi (sh A) (sort e)) := .wk y x
  have z := Has.start x
  have a := Has.app (B := sort e) p z
  have t := applyConv (idTy r (Has.wk x x)) z (.red .refl)
  rw [inst_ren_succ] at t
  exact ⟨.prod x a (r.rule _), .prod x (.app (B := sort e) p t) (r.rule _)⟩

theorem fixed (r : Rules P e) :
    R P [] (new e) (sort e) ∧ R P [] (old e) (sort e) ∧ R P [] (actual e) (new e) ∧
      R P [] (simple e) (sort e) ∧ R P [] (simpleOld e) (sort e) := by
  have x : R P [] (sort e) (sort e) := .ax r.ax
  have a : R P [sort e] (var 0) (sort e) := .start x
  have u := predForm r a
  have p : R P [predTy e (var 0), sort e] (var 0) (predTy e (var 1)) := .start u
  obtain ⟨b, c⟩ := predUse r (Has.wk a u) p
  have m := Has.prod u (arrowTy r b b) (r.rule _)
  have n := Has.prod x m (r.rule _)
  exact ⟨n, .prod x (.prod u (arrowTy r b c) (r.rule _)) (r.rule _),
    .abs (.abs (idTy r b) m) n, .prod x (.prod u b (r.rule _)) (r.rule _),
    .prod x (.prod u c (r.rule _)) (r.rule _)⟩

theorem atNew (r : Rules P e) : R P [] (new e) (sort e) := (fixed r).1
theorem atOld (r : Rules P e) : R P [] (old e) (sort e) := (fixed r).2.1
theorem typed (r : Rules P e) : R P [] (actual e) (new e) := (fixed r).2.2.1

end FrontierResearch.FixedPredicate
