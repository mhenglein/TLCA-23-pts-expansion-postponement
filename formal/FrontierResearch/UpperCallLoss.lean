import FrontierResearch.UpperCallReady

namespace FrontierResearch.UpperCall
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules)
open HeadCall (Recover)
open Spines (feed)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q s t : S} {A B U W : Tm S}
  {a b d f g h m n r w y z : Tm S} {args : List (Tm S)} {j k l : Nat}

/-- The type of the response is unrestricted. Invert k before
    substituting the constant function for it. -/
theorem project (r : Rules P e) (w : R P Γ W (sort t))
    (h : Recover P (tag e W :: Γ) (app (var 0) (sh m))) :
    ∃ n U, Red m n ∧ Red W U ∧ R P Γ n U := by
  obtain ⟨_, p, _, d⟩ := h
  obtain ⟨_, rfl, q⟩ := ContextForce.spine p
  obtain ⟨_, _, k, a, _⟩ := Pair.appInv d
  obtain ⟨_, _, j, l, _⟩ := (Pair.varInv k .zero).pi_inv
  cases j
  have v := piSort r w
  have g := Has.abs (((valid w).extend w).sorts r.ax) v
  have b := instantiate a g
  have y := l.sub (single (lam W (sort e)))
  have z := q.sub (single (lam W (sort e)))
  rw [← inst, sh, inst_ren_succ] at z
  rw [← inst, inst_ren_succ] at y
  exact ⟨_, _, z, y, b⟩

theorem Ready.loss (r : Rules P e) (h : Ready P e Γ s A B f a args W) :
    ∃ m, Red (feed (app f a) args) m ∧
      ¬ Recover P (tag e W :: Γ) (app (var 0) (sh m)) := by
  apply Classical.byContradiction
  intro h₀
  apply h.fail
  intro m p
  obtain ⟨_, w⟩ := h.sorted
  exact project r w (Classical.byContradiction (fun k => h₀ ⟨_, p, k⟩))

theorem Ready.immediate (r : Rules P e) (h : Ready P e Γ s A B f a args W) :
    R P (tag e W :: Γ) (app (probe (pi A B) (a :: args)) (sh f)) (sort e) ∧
    R P (tag e W :: Γ) (instanceOf f (a :: args)) (sort e) := by
  obtain ⟨_, w⟩ := h.sorted
  have v := weaken (piSort r w)
  constructor
  · exact .app (.abs h.typed (piSort r (v.only h.prod))) (v.only h.exactHead)
  rw [← plugProbe]
  exact instantiate h.typed (v.only h.exactHead)

theorem Ready.later (r : Rules P e) (h : Ready P e Γ s A B f a args W) :
    ∃ n, Red (instanceOf f (a :: args)) n ∧ ¬ Recover P (tag e W :: Γ) n := by
  obtain ⟨m, p, k⟩ := h.loss r
  exact ⟨_, .app .refl (p.ren _), k⟩

end FrontierResearch.UpperCall
