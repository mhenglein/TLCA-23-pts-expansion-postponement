import FrontierResearch.Parallel

namespace FrontierResearch.Development
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {m a b A B T : Tm S}

theorem mono (r : Red a b) : Red (dev a) (dev b) :=
  r.preserve (Q := fun t => Red (dev a) (dev t))
    (fun s p => s.trans p.triangle.triangle.red) .refl

theorem renames (m : Tm S) (ρ : Nat → Nat) :
    dev (m.ren ρ) = (dev m).ren ρ := by
  induction m generalizing ρ with
  | var | sort => rfl
  | pi _ _ i j | lam _ _ i j => simp only [ren, dev, i, j]
  | app f a i j =>
    cases f with
    | lam A b =>
      have hb (ρ : Nat → Nat) : dev (b.ren (under ρ)) = (dev b).ren (under ρ) :=
        (Tm.lam.inj (i ρ)).2
      simp only [ren, dev, hb, j, ren_inst]
    | _ => simp only [ren, dev] at i ⊢; simp only [i, j]

/-- Substitution can expose a fresh redex in function position. -/
theorem substitutes (m : Tm S) (σ : Nat → Tm S) :
    Red ((dev m).sub (fun i => dev (σ i))) (dev (m.sub σ)) := by
  have up (σ : Nat → Tm S) : lift (fun i => dev (σ i)) = fun i => dev (lift σ i) := by
    funext i
    cases i with
    | zero => rfl
    | succ => exact (renames _ _).symm
  induction m generalizing σ with
  | var | sort => exact .refl
  | pi _ _ i j =>
    simp only [dev, sub, up]
    exact .pi (i _) (j _)
  | lam _ _ i j =>
    simp only [dev, sub, up]
    exact .lam (i _) (j _)
  | app f a i j =>
    cases f with
    | lam L b =>
      obtain ⟨_, _, eq, _, r⟩ := Root.fromLam (A := (dev L).sub (fun n => dev (σ n)))
        (b := (dev b).sub (lift (fun n => dev (σ n)))) (i σ)
      change lam _ _ = lam _ _ at eq
      cases eq
      simp only [dev, sub_inst, sub]
      exact .trans (r.sub (single _)) (Root.arg _ (j σ))
    | var k =>
      cases e : σ k with
      | lam L b =>
        change Red (app (dev (σ k)) _) (dev (app (σ k) _))
        rw [e]
        exact .trans (.app .refl (j σ)) .beta
      | _ =>
        change Red (app (dev (σ k)) _) (dev (app (σ k) _))
        rw [e]
        exact .app .refl (j σ)
    | _ => exact .app (i σ) (j σ)

theorem instantiates (b a : Tm S) :
    Red ((dev b).inst (dev a)) (dev (b.inst a)) := by
  have e : single (dev a) = fun i => dev (single a i) := by
    funext i; cases i <;> rfl
  rw [inst, e]
  exact substitutes b (single a)

/-- At a visible redex the developed argument type must reduce to the
    developed binder. The requirement is empty for every other application. -/
def Fits (f X : Tm S) :=
  ∀ L b, f = lam L b → Red (dev X) (dev L)

/-- The rules of R with the single side condition Fits at application. -/
inductive Aligned (P : Spec S) : List (Tm S) → Tm S → Tm S → Prop
  | ax {s t} : P.ax s t → Aligned P [] (sort s) (sort t)
  | start {Γ : List (Tm S)} {A : Tm S} {s : S} : Aligned P Γ A (sort s) → Aligned P (A :: Γ) (var 0) (A.ren Nat.succ)
  | wk {Γ : List (Tm S)} {m T A : Tm S} {s : S} : Aligned P Γ m T → Aligned P Γ A (sort s) →
      Aligned P (A :: Γ) (m.ren Nat.succ) (T.ren Nat.succ)
  | prod {Γ : List (Tm S)} {A B : Tm S} {s t u : S} : Aligned P Γ A (sort s) → Aligned P (A :: Γ) B (sort t) →
      P.rule s t u → Aligned P Γ (pi A B) (sort u)
  | abs {Γ : List (Tm S)} {A b B : Tm S} {s : S} : Aligned P (A :: Γ) b B → Aligned P Γ (pi A B) (sort s) →
      Aligned P Γ (lam A b) (pi A B)
  | app {Γ : List (Tm S)} {f a A B : Tm S} : Aligned P Γ f (pi A B) → Aligned P Γ a A → Fits f A →
      Aligned P Γ (app f a) (B.inst a)
  | reduce {Γ : List (Tm S)} {m A B : Tm S} : Aligned P Γ m A → Red A B → Aligned P Γ m B

theorem forget (g : Aligned P Γ m T) : R P Γ m T := by
  induction g with
  | ax h => exact .ax h
  | start _ i => exact .start i
  | wk _ _ i j => exact .wk i j
  | prod _ _ rule i j => exact .prod i j rule
  | abs _ _ i j => exact .abs i j
  | app _ _ _ i j => exact .app i j
  | reduce _ r i => exact .reduce rfl i r

private theorem application {f : Tm S} (h : Fits f A) (i : R P Γ (dev f) (pi (dev A) (dev B)))
    (j : R P Γ (dev a) (dev A)) : R P Γ (dev (app f a)) (dev (B.inst a)) := by
  apply Has.reduce rfl _ (instantiates B a)
  cases f with
  | lam X b =>
    obtain ⟨E, _, s, g, _⟩ := Repair.generation (A := dev X) (b := dev b) i
    obtain ⟨_, _, e, _, k⟩ := s.pi_inv
    cases e
    exact .reduce rfl (instantiate g (.reduce rfl j (h _ _ rfl))) (k.sub (single _))
  | _ => exact .app i j

theorem develop (g : Aligned P Γ m T) :
    R P (Γ.map dev) (dev m) (dev T) := by
  induction g with
  | ax h => exact .ax h
  | start _ i => rw [renames]; exact .start i
  | wk _ _ i j => rw [renames, renames]; exact .wk i j
  | prod _ _ rule i j => exact .prod i j rule
  | abs _ _ i j => exact .abs i j
  | app _ _ h i j => exact application h i j
  | reduce _ r i => exact .reduce rfl i (mono r)

end FrontierResearch.Development
