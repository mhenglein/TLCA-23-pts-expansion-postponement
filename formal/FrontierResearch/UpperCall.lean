import FrontierResearch.PredicateUseFinal
import FrontierResearch.FirstGap

namespace FrontierResearch.UpperCall
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules dummy applyConv dummySort)
open NormalReturn (arrRen)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p s t : S} {A X T U : Tm S}
  {a b c d f g h m n r w x y z : Tm S} {j k l : Nat}

/-- Reduction of the *subject* is directed from the witness to the input. -/
def Expansion (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ n U, Red n m ∧ Red U T ∧ R P Γ n U ∧
    ((∃ p, U = sort p) ∨ ∃ s, R P Γ U (sort s))

theorem Expansion.sorted (v : Expansion P Γ m (sort s)) :
    ∃ n, Red n m ∧ R P Γ n (sort s) := by
  obtain ⟨_, _, j, g, x, _⟩ := v
  exact ⟨_, j, .reduce rfl x g⟩

theorem cast (r : Rules P e) (x : R P Γ X (sort s))
    (u : R P Γ U (sort t)) (m₀ : R P Γ m U) (c : Conv U X) :
    ∃ n, Red n m ∧ R P Γ n X := by
  have a := dummySort r x
  have b := dummySort r u
  have d := Has.start a
  rw [dummy, arrRen] at d
  have g := Has.app d ((valid d).sorts r.ax)
  rw [inst_ren_succ] at g
  have f := Has.abs g (Has.prod a (Has.wk x a) (r.left _))
  have y := Has.abs (Has.wk m₀ ((valid m₀).sorts r.ax)) b
  have k : Conv (dummy e U) (dummy e X) := by
    obtain ⟨_, l, h⟩ := c.join
    exact (Conv.red (.pi .refl (l.ren _))).trans (.symm (.red (.pi .refl (h.ren _))))
  have z := applyConv f y k
  rw [inst_ren_succ] at z
  refine ⟨_, Red.beta.trans ?_, z⟩
  have h := Red.beta (A := sort e) (b := sh m) (a := sort e)
  rw [inst_ren_succ] at h
  exact h

theorem Expansion.atType (r : Rules P e) (v : Expansion P Γ m T)
    (x : R P Γ X (sort s)) (c : Conv T X) :
    ∃ n, Red n m ∧ R P Γ n X := by
  obtain ⟨_, U, j, g, f, b⟩ := v
  have k := (Conv.red g).trans c
  have d : ∃ t, R P Γ U (sort t) := by
    rcases b with ⟨_, rfl⟩ | u
    · obtain ⟨_, l, h⟩ := k.join
      rw [l.fromSort] at h
      obtain ⟨_, a⟩ := NormalTelescope.hasAxiom (Subject.reduction (Subject.sound x) h)
      exact ⟨_, (valid x).sorts a⟩
    exact u
  obtain ⟨_, w⟩ := d
  obtain ⟨_, l, z⟩ := cast r x w f k
  exact ⟨_, l.trans j, z⟩

end FrontierResearch.UpperCall
