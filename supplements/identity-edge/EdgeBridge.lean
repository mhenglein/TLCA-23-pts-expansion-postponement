import EdgeBind

namespace FrontierResearch.IdentityEdge
open Tm Regular Root Spines Alternating Pivotal
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M : Pool S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {X Y A B T U f d k i m : Tm S} {xs : List (Tm S)}

open ClosedReturn (body)
open NormalReturn (arr)
open ContextStep (sh)

def bridge (e : S) (A f d : Tm S) := lam (H e) (body e A f d)

theorem three (r : Rules P e) (v : Valid P .only Γ)
    (x : Upper P Γ X (sort e)) (j : Upper P Γ f X) (p : X = pi A (sort e))
    (a : Upper P Γ d A) (l : Lower P Γ i (H e)) :
    Handles P Γ (app (app (app i X) f) d) (sort e) := by
  subst X
  have g := x.1
  have ht := Subject.sound (anywhere (ClosedReturn.fixed r).2.2.1 v)
  have path : Spine P (Upper P) Γ (H e) [pi A (sort e), f, d] (sort e) := by
    refine .cons (.red .refl) ht g x ?_
    change Spine _ _ _ (pi _ ((pi A (sort e)).ren Nat.succ)) _ _
    refine .cons (.red .refl) (.prod g (.wk g g) (r.rule _)) j.1 j ?_
    rw [inst_ren_succ]
    exact .cons (.red .refl) g a.1 a (.nil (.red .refl))
  intro Y q
  exact (openLow P l).2.2.here v path q

theorem expose (e : S) (A f d i : Tm S) (ρ : Nat → Nat) :
    ((body e A f d).ren (under ρ)).inst i =
    app (app (app i (pi (A.ren ρ) (sort e))) (f.ren ρ)) (d.ren ρ) := by
  have h (a : Tm S) : ((sh a).ren (under ρ)).inst i = a.ren ρ := by
    unfold sh
    rw [ren_ren, ← inst_ren_succ (a.ren ρ) i, ren_ren]
    rfl
  change app (app (app i (((sh _).ren (under ρ)).inst i))
    (((sh f).ren (under ρ)).inst i)) (((sh d).ren (under ρ)).inst i) = _
  rw [h, h, h]
  rfl

theorem bridgeUpper (r : Rules P e) (v : Valid P .only Γ) (g : GoodType P Γ A)
    (x : Upper P Γ f (pi A (sort e))) (y : Upper P Γ d A) :
    Upper P Γ (bridge e A f d) (K e) := by
  have ht := anywhere (ClosedReturn.fixed r).2.2.1 v
  have h := Subject.sound ht
  obtain ⟨s, ds⟩ := y.2.1
  have a := arrowUpper r v ds g
  refine bindUpper r h ?_ ?_ ?_
  · have i : D P (H e :: Γ) (var 0) (H e) := .start h
    have j : D P (H e :: Γ) (app (var 0) (sh (arr A (sort e))))
        (arr (sh (arr A (sort e))) (sh (arr A (sort e)))) :=
      .app (B := pi (var 0) (var 1)) i (.wk a.1 h)
    have l := Has.app (B := sh (sh (arr A (sort e)))) j (.wk x.1 h)
    rw [inst_ren_succ] at l
    exact .app (B := sort e) l (.wk y.1 h)
  · intro Δ ρ w V p
    change Red (H e) V at p
    cases (ClosedReturn.fixed r).1.frozen p
    exact ⟨_, _, .refl, w.only ht⟩
  · intro Δ ρ m w l
    rw [expose]
    intro V p
    exact three r w.valid (FirstGap.future a w) (FirstGap.future x w) rfl
      (FirstGap.future y w) l p

def Accepts (P : Spec S) (e : S) :=
  ∀ ⦃Γ k⦄, Valid P .only Γ → Upper P Γ k (K e) → Handles P Γ (app k (identity e)) (sort e)

theorem eliminate (r : Rules P e) (a : Accepts P e) (v : Valid P .only Γ)
    (g : GoodType P Γ A) (x : Upper P Γ f (pi A (sort e))) (y : Upper P Γ d A) :
    Handles P Γ (app f d) (sort e) := by
  intro V path
  exact a v (bridgeUpper r v g x y) ((ClosedReturn.reveal e A f d).trans path)

theorem acceptsOfNoSelf (r : Rules P e)
    (h : ∀ Γ, ¬ Edge P (point Γ e) (point Γ e)) : Accepts P e := by
  intro Γ k v u
  exact Classical.byContradiction (p := Handles P Γ (app k (identity e)) (sort e)) fun bad => h Γ (self r ⟨v, u, bad⟩)

end FrontierResearch.IdentityEdge
