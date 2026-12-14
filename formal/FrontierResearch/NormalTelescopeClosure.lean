import FrontierResearch.NormalTelescopeParameters

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)
variable {w v u : Params P} {ψ : Nat → Nat}

theorem Locals.pack (d : Locals w Γ Δ) (r : Rules P e)
    (g : R P (Δ ++ w.ctx) T (sort e)) : R P w.ctx (prod Δ T) (sort e) := by
  induction d generalizing T with
  | nil => exact g
  | cons _ _ x _ i => exact i (.prod x g (r.rule _))

theorem Locals.lambda (d : Locals w Γ Δ) (r : Rules P e)
    (g : R P (Δ ++ w.ctx) m T) (t : R P (Δ ++ w.ctx) T (sort e)) :
    R P w.ctx (abs Δ m) (prod Δ T) := by
  induction d generalizing m T with
  | nil => exact g
  | cons _ _ x _ i =>
    have y := Has.prod x t (r.rule _)
    exact i (.abs g y) y

theorem Locals.nprod (d : Locals w Γ Δ) (n : NF T) : NF (prod Δ T) := by
  induction d generalizing T with
  | nil => exact n
  | cons _ a _ _ i => exact i (.pi a n)

theorem Locals.nabs (d : Locals w Γ Δ) (n : NF m) : NF (abs Δ m) := by
  induction d generalizing m with
  | nil => exact n
  | cons _ a _ _ i => exact i (.lam a n)

theorem Locals.conv (d : Locals w Γ Δ) (h : Conv (A.sub (lifted Δ w.sub))
    (B.sub (lifted Δ w.sub))) : Conv ((prod Δ A).sub w.sub) ((prod Δ B).sub w.sub) := by
  induction d generalizing A B with
  | nil => exact h
  | cons _ _ _ _ i =>
    obtain ⟨_, x, y⟩ := h.join
    apply i
    exact .trans (.red (.pi .refl x)) (.symm (.red (.pi .refl y)))

/-- Reopen a closure with the current local variables. This also
    proves the beta path after specialization of the new parameters. -/
theorem Locals.reopen (d : Locals w Γ Δ) (h : Later w v ρ)
    (x : R P v.ctx f ((prod Δ T).ren ρ)) (n : NF f) (k : NonLam f)
    (b : Red (f.sub v.sub) ((abs Δ m).sub w.sub)) :
    ∃ g, R P (move Δ ρ ++ v.ctx) g (T.ren (raised Δ ρ)) ∧ NF g ∧ NonLam g ∧
      Red (g.sub (lifted (move Δ ρ) v.sub)) (m.sub (lifted Δ w.sub)) := by
  induction d generalizing T m with
  | nil => exact ⟨_, x, n, k, b⟩
  | @cons Γ Δ A X s d _ y _ i =>
    obtain ⟨g, u, a, l, p⟩ := i (T := pi X T) (m := lam X m) x b
    have j := ContextInput.fresh (d.shift h y) u
    refine ⟨_, j, .app (a.ren _) .var (NonLam.ren l _), (by intro _ _ eq; cases eq), ?_⟩
    rw [sub] at p
    rw [move, lifted, lifted, sub, sub_ren_succ]
    exact ((Red.app (p.ren Nat.succ) .refl).trans .beta).trans
      (by
        change Red (ContextStep.underOne (m.sub (lift (lifted Δ w.sub))) |>.inst (var 0)) _
        rw [ContextStep.cancel]; exact .refl)

def dummy (e : S) (X : Tm S) := arr (sort e) X

theorem dummySort (r : Rules P e) (d : R P Γ X (sort s)) :
    R P Γ (dummy e X) (sort e) := by
  have w := (valid d).sorts r.ax
  exact .prod w (.wk d w) (r.left _)

theorem dummyConv (e : S) (h : Conv (A.sub σ) (B.sub σ)) :
    Conv ((dummy e A).sub σ) ((dummy e B).sub σ) := by
  unfold dummy
  rw [arrSub, arrSub]
  obtain ⟨_, x, y⟩ := h.join
  exact .trans (.red (.pi .refl (x.ren _))) (.symm (.red (.pi .refl (y.ren _))))

theorem dummyApply (x : R P Γ f ((dummy e Y).ren ρ)) (r : Rules P e) :
    R P Γ (app f (sort e)) (Y.ren ρ) := by
  unfold dummy at x
  rw [arrRen] at x
  have y := Has.app x ((valid x).sorts r.ax)
  rw [inst_ren_succ] at y
  exact y

theorem dummyBeta (h : Red (f.sub σ) ((wrap e m).sub τ)) :
    Red ((app f (sort e)).sub σ) (m.sub τ) := by
  unfold wrap sh at h
  rw [sub, sub_ren_succ] at h
  exact ((Red.app h .refl).trans .beta).trans
    (by rw [inst_ren_succ]; exact .refl)

end FrontierResearch.NormalTelescope
