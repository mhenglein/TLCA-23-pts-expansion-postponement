import FrontierResearch.NormalTelescopeTest

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)

def wrap (e : S) (m : Tm S) := lam (sort e) (sh m)
def check (e : S) (E : Tm S) := pi (arr (sort e) E) (sort e)
def target (e : S) (E : Tm S) := arr E (arr (check e E) (sort e))
def body (e : S) (E : Tm S) :=
  lam E (lam (sh (check e E)) (app (var 0) (wrap e (var 1))))

theorem arrSub (A B : Tm S) (σ : Nat → Tm S) :
    (arr A B).sub σ = arr (A.sub σ) (B.sub σ) := by
  simp only [arr, sub, sub_ren_succ]

theorem checkRen (e : S) (E : Tm S) (ρ : Nat → Nat) :
    (check e E).ren ρ = check e (E.ren ρ) := by
  rw [check, ren, arrRen]
  rfl

theorem checkSub (e : S) (E : Tm S) (σ : Nat → Tm S) :
    (check e E).sub σ = check e (E.sub σ) := by
  rw [check, sub, arrSub]
  rfl

theorem targetSub (e : S) (E : Tm S) (σ : Nat → Tm S) :
    (target e E).sub σ = target e (E.sub σ) := by
  rw [target, arrSub, arrSub, checkSub]
  rfl

theorem bodySub (e : S) (E : Tm S) (σ : Nat → Tm S) :
    (body e E).sub σ = body e (E.sub σ) := by
  simp only [body, sub, sub_ren_succ, checkSub]
  rfl

theorem wrapRen (e : S) (m : Tm S) (ρ : Nat → Nat) :
    (wrap e m).ren ρ = wrap e (m.ren ρ) := by
  simp only [wrap, sh, ren, ren_ren]
  rfl

theorem checkSorted (r : Rules P e) (d : R P Z E (sort e)) :
    R P Z (check e E) (sort e) := by
  have h := (valid d).sorts r.ax
  have y := Has.prod h (.wk d h) (r.rule _)
  exact .prod y (.wk h y) (r.rule _)

theorem targetSorted (r : Rules P e) (d : R P Z E (sort e)) :
    R P Z (target e E) (sort e) := by
  have k := checkSorted r d
  have z := Has.prod k (.wk ((valid d).sorts r.ax) k) (r.rule _)
  exact .prod d (.wk z d) (r.rule _)

theorem bodyTyped (r : Rules P e) (d : R P Z E (sort e)) :
    R P Z (body e E) (target e E) := by
  have h := (valid d).sorts r.ax
  have k := checkSorted r d
  have z := Has.wk k d
  have y := Has.wk (Has.start d) z
  have w := Has.wk (Has.wk h d) z
  have u := Has.prod w (.wk (.wk (.wk d d) z) w) (r.rule _)
  have v := Has.abs (.wk y w) u
  have f : R P (sh (check e E) :: E :: Z) (var 0) (check e (sh (sh E))) := by
    have eq : sh (sh (check e E)) = check e (sh (sh E)) := by
      unfold sh; rw [checkRen, checkRen]
    rw [← eq]
    exact .start z
  have b := Has.app f v
  exact .abs (.abs b (.prod z w (r.rule _))) (targetSorted r d)

theorem checkNF (e : S) (n : NF E) : NF (check e E) :=
  .pi (.pi .sort (n.ren _)) .sort

theorem targetNF (e : S) (n : NF E) : NF (target e E) :=
  .pi n ((NF.pi (checkNF e n) NF.sort).ren _)

theorem bodyNF (e : S) (n : NF E) : NF (body e E) :=
  .lam n (.lam ((checkNF e n).ren _) (.app .var (.lam .sort .var) (by intro _ _ h; cases h)))

theorem compute (e : S) (E m g : Tm S) :
    Red (app (app (body e E) m) g) (app g (wrap e m)) := by
  have x := Red.app (Red.beta (A := E)
    (b := lam (sh (check e E)) (app (var 0) (wrap e (var 1)))) (a := m)) (Red.refl (t := g))
  apply x.trans
  refine Red.beta.trans ?_
  simp only [inst, sub, lift, single, wrap, sh, ren, sub_ren_succ]
  rw [← inst, inst_ren_succ]
  exact .refl

end FrontierResearch.NormalTelescope
