import FrontierResearch.ContextStep

namespace FrontierResearch.ContextInput
open Tm Regular ContextStep
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {A B L f h b a : Tm S} {e p q : S}

def checker (e : S) (A B : Tm S) := pi A (pi B (sort e))

/-- The three product rules used to form the auxiliary declarations
    and the test lambda are all of this kind. -/
structure Rules (P : Spec S) (e : S) : Prop where
  ax : P.ax e e
  rule : ∀ p, P.rule p e e

theorem prepare (u : Rules P e) (d : R P Γ (pi A B) (sort p)) :
    R P Γ (checker e A B) (sort e) := by
  obtain ⟨_, _, x, y, _⟩ := Pair.form d
  have s : R P (A :: Γ) (sort e) (sort e) := (valid y).sorts u.ax
  exact .prod x (.prod y (.wk s y) (u.rule _)) (u.rule _)

/-- An exact new variable may always be used. -/
theorem fresh (x : R P Γ A (sort q)) (k : R P Γ f (pi A B)) :
    R P (A :: Γ) (app (sh f) (var 0)) B := by
  have t := Has.app (B := underOne B) (.wk k x) (.start x)
  rwa [cancel] at t

theorem formations (u : Rules P e) (x : R P Γ A (sort q))
    (k : R P Γ h (checker e A B)) (f : R P Γ (lam A b) (pi A B))
    (d : R P (A :: Γ) b B) :
    R P Γ (former A h (lam A b)) (sort e) ∧ R P Γ (latter A h b) (sort e) := by
  have t : R P (A :: Γ) (app (sh h) (var 0)) (pi B (sort e)) := fresh x k
  exact ⟨.prod x (.app (B := sort e) t (fresh x f)) (u.rule _),
    .prod x (.app (B := sort e) t d) (u.rule _)⟩

private theorem formerInst (h f a : Tm S) :
    (tagged h (app (sh f) (var 0))).inst a = app (app h a) (app f a) := by
  change app (app ((sh h).inst a) a) (app ((sh f).inst a) a) = _
  rw [inst_ren_succ, inst_ren_succ]

theorem formerShift (A h f : Tm S) : sh (former A h f) = former (sh A) (sh h) (sh f) := by
  simp only [former, tagged, sh, ren, ren_ren]
  rfl

theorem latterShift (A h b : Tm S) :
    sh (latter A h b) = latter (sh A) (sh h) (underOne b) := by
  simp only [latter, tagged, sh, underOne, ren, ren_ren]
  rfl

/-- Calling g at a needs no sorting of the actual B[a]. Reduce the
    assigned domains of h, f and g separately to the argument type. -/
theorem useBefore (k : R P Γ h (checker e A B))
    (l : R P Γ f (pi A B)) (w : R P Γ (former A h f) (sort e))
    (y : R P Γ a L) (r : Red A L) :
    R P (former A h f :: Γ) (app (var 0) (sh a)) (sh (app (app h a) (app f a))) ∧
    R P Γ (app (app h a) (app f a)) (sort e) := by
  have t : R P Γ (app h a) (pi (B.inst a) (sort e)) :=
    .app (B := pi B (sort e)) (.reduce rfl k (.pi r .refl)) y
  have p : R P Γ (app f a) (B.inst a) := .app (.reduce rfl l (.pi r .refl)) y
  have z : R P Γ (app (app h a) (app f a)) (sort e) := .app (B := sort e) t p
  have j : R P (former A h f :: Γ) (var 0) (former (sh A) (sh h) (sh f)) := by
    rw [← formerShift]
    exact .start w
  have g := Has.app (B := tagged (sh h) (app (sh (sh f)) (var 0)))
    (.reduce rfl j (.pi (r.ren Nat.succ) .refl)) (.wk y w)
  rw [formerInst] at g
  exact ⟨g, z⟩

theorem input (u : Rules P e) (k : R P Γ h (checker e A B))
    (l : R P Γ f (pi A B)) (w : R P Γ (former A h f) (sort e))
    (y : R P Γ a L) (r : Red A L) :
    R P (former A h f :: Γ) (subject e a)
      (pi (sort e) (sh (sh (app (app h a) (app f a))))) := by
  obtain ⟨g, z⟩ := useBefore k l w y r
  have s : R P (former A h f :: Γ) (sort e) (sort e) := (valid g).sorts u.ax
  exact .abs (.wk g s) (.prod s (.wk (.wk z w) s) (u.rule _))

theorem useAfter (w : R P Γ (latter A h b) (sort e)) (y : R P Γ a L) (r : Red A L) :
    R P (latter A h b :: Γ) (app (var 0) (sh a)) (sh (app (app h a) (b.inst a))) := by
  have j : R P (latter A h b :: Γ) (var 0) (latter (sh A) (sh h) (underOne b)) := by
    rw [← latterShift]
    exact .start w
  have g := Has.app (B := tagged (sh h) (underOne b))
    (.reduce rfl j (.pi (r.ren Nat.succ) .refl)) (.wk y w)
  have t : (tagged (sh h) (underOne b)).inst (sh a) =
      sh (app (app h a) (b.inst a)) := by
    change app (app ((sh (sh h)).inst (sh a)) (sh a)) ((underOne b).inst (sh a)) = _
    rw [inst_ren_succ, ← ren_inst]
    rfl
  rwa [t] at g

end FrontierResearch.ContextInput
