import FrontierResearch.FixedPredicateAfter

namespace FrontierResearch.FixedPredicate
open Tm Regular
open NormalTelescope (Rules Tel dummy anywhere applyConv dummySort)
open SingleChange (SomeSort longer)
open HeadCall (CanType)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p t : S}
  {A C Y U F f g b a d z : Tm S} {j k l : Nat}

theorem useSimple (x : R P Γ f (simple e)) (y : R P Γ A (sort e))
    (z : R P Γ F (predTy e A)) : R P Γ (twoArgs f A F) (plain A F) := by
  have g := openBind x y z
  rwa [plainSub, sub, sub, two0, two1] at g

theorem useNew (x : R P Γ f (new e)) (y : R P Γ A (sort e)) (z : R P Γ F (predTy e A))
    (u : R P Γ a (plain A F)) : R P Γ (useAt f A F a) (plain A F) := by
  have g := openBind x y z
  rw [NormalTelescope.arrSub, plainSub, sub, sub, two0, two1] at g
  have t := Has.app g u
  rwa [inst_ren_succ] at t

theorem conclude (r : Rules P e) (v : Frame P e A Y C)
    (y : Valid P .only Δ) (d : R P (Y :: Δ) f (sectionTy e A C))
    (l : Red C U) (u : R P [Y] U (sort p)) :
    R P Δ (inner e Y f) (pi Y (dummy e U)) ∧ R P Δ (pi Y (dummy e U)) (sort e) := by
  have g := applyConv d ((valid d).vars (SingleChange.firstVar v.right _)) v.compatible.symm
  rw [plainInst] at g
  have h := Has.app (Has.reduce rfl g (head r v).red) ((valid d).sorts r.ax)
  rw [inst_ren_succ] at h
  have j := dummySort r (longer (Γ := [Y]) (Δ := Δ) (v.validAt y) u)
  have k := Has.prod (anywhere v.right y) j (r.rule _)
  exact ⟨.abs (.abs (.wk (.reduce rfl h l) ((valid d).sorts r.ax)) j) k, k⟩

theorem restoreSimple (r : Rules P e) (v : Frame P e A Y C) (h : SomeSort P [Y] C) :
    CanType P [simple e] (shortForm e A Y C) := by
  have u := (fixed r).2.2.2.1
  have g := Tel.nil.valid.extend u
  have w := v.validAt g
  obtain ⟨_, _, l, y⟩ := h
  exact ⟨_, (conclude r v g (useSimple (w.vars (secondVar u _))
    (anywhere v.left w) (anywhere (v.pred r) w)) l y).1⟩

theorem restore (r : Rules P e) (v : Frame P e A Y C) (h : SomeSort P [Y] C)
    (g : Valid P .only Δ) (x : R P (Y :: sectionTy e A C :: Δ) f (new e)) :
    CanType P Δ (subject e A Y C f) := by
  have b := anywhere (v.section r) g
  have w := valid x
  have j := useNew x (anywhere v.left w) (anywhere (v.pred r) w)
    (w.vars (SingleChange.includeVars (secondVar (v.section r) _) Δ))
  obtain ⟨_, _, l, y⟩ := h
  obtain ⟨a, t⟩ := conclude r v (g.extend b) j l y
  exact ⟨_, .abs a (.prod b t (r.rule _))⟩

end FrontierResearch.FixedPredicate
