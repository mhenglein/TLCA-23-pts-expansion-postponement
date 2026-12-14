import FrontierResearch.PenultimateFinal

namespace FrontierResearch.ThreeInputs
open Tm Regular
open NormalTelescope (Rules anywhere)
open NormalReturn (arr arrRen)
open ExtraArgument.Fixed (NF NonLam)
open ClosedReturn (H body applyId)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p t : S} {A B L : Tm S}
  {v b f g h r x y : Tm S} {i j k l : Nat}

def spine (x A f b : Tm S) := app (app (app x A) f) b
def family (e : S) (L f b : Tm S) := pi (H e) (body e L f b)

def headType (e : S) :=
  pi (sort e) (pi (arr (var 0) (sort e)) (pi (var 1) (family e (var 2) (var 1) (var 0))))

theorem normalSpine (v : NF x) (k : NonLam x) (l : NF L) (y : NF f) (t : NF b) :
    NF (spine x L f b) :=
  .app (.app (.app v l k) y (by intro _ _ g; cases g)) t (by intro _ _ g; cases g)

theorem normalFamily (e : S) (l : NF L) (y : NF f) (t : NF b) :
    NF (family e L f b) :=
  .pi (.pi .sort (.pi .var .var)) (normalSpine .var (by intro _ _ g; cases g)
    ((show NF (arr L (sort e)) from .pi l .sort).ren _) (y.ren _) (t.ren _))

theorem normalHead (e : S) : NF (headType e) :=
  .pi .sort (.pi (.pi .var .sort) (.pi .var (normalFamily e .var .var .var)))

theorem sortArrow (r : Rules P e) (l : R P Γ L (sort e)) :
    R P Γ (arr L (sort e)) (sort e) := .prod l (((valid l).extend l).sorts r.ax) (r.rule _)

theorem sorted (r : Rules P e) (l : R P Γ L (sort e)) (y : R P Γ f (arr L (sort e)))
    (t : R P Γ b L) : R P Γ (family e L f b) (sort e) := by
  have p := anywhere (ClosedReturn.fixed r).2.2.1 (valid l)
  have i : R P (H e :: Γ) (var 0) (H e) := .start p
  have j := applyId i (.wk (sortArrow r l) p) (.wk y p)
  rw [arrRen] at j
  exact .prod p (.app (B := sort e) j (.wk t p)) (r.rule _)

theorem fixedHead (r : Rules P e) : R P [] (headType e) (sort e) := by
  have x : R P [] (sort e) (sort e) := .ax r.ax
  have l : R P [sort e] (var 0) (sort e) := .start x
  have h := sortArrow r l
  have b := Has.wk l h
  exact .prod x (.prod h (.prod b
    (sorted r (.wk b b) (.wk (.start h) b) (.start b)) (r.rule _)) (r.rule _)) (r.rule _)

end FrontierResearch.ThreeInputs
