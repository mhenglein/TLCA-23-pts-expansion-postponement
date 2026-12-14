import WorldSeal

namespace FrontierResearch.ClosedWorld
open Tm Regular Root
open Spines (Spine feed convRen renId changeH expandH feedRed Stuck neutralStep)
open Alternating (Node Pool Incl usePool)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open UpperCall (Moves)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M J : Pool S}
  {Γ Δ Ξ Z : List (Tm S)} {ρ τ : Nat → Nat} {j : Nat}
  {X Y A B T U f d k i m n b : Tm S} {xs : List (Tm S)}

theorem arrowUpper (r : Rules P e) (v : World P Γ) (a : D P Γ A (sort s))
    (x : Good P Γ A) : Upper P Γ (pi A (sort e)) (sort e) := by
  have h := Subject.sound (v.valid.sorts r.ax)
  refine ⟨.prod a (.wk h a) (r.rule _), ⟨_, h⟩, sortGood r.ax, ?_⟩
  intro Δ ρ w
  exact atSort (arrowHandles r (x w))

open NormalReturn (arr)
open ContextStep (sh)

def bridge (e : S) (A f d : Tm S) := lam (H e) (ClosedReturn.body e A f d)

theorem three (r : Rules P e) (v : World P Γ)
    (x : Upper P Γ X (sort e)) (j : Upper P Γ f X) (p : X = pi A (sort e))
    (a : Upper P Γ d A) (l : Lower P Γ i (H e)) :
    Handles P Γ (app (app (app i X) f) d) (sort e) := by
  subst X
  have g := x.typed
  have ht := Subject.sound (anywhere (ClosedReturn.fixed r).2.2.1 v.valid)
  have path : Spine P (Upper P) Γ (H e) [pi A (sort e), f, d] (sort e) := by
    refine .cons (.red .refl) ht g x ?_
    change Spine _ _ _ (pi _ ((pi A (sort e)).ren Nat.succ)) _ _
    refine .cons (.red .refl) (.prod g (.wk g g) (r.rule _)) j.typed j ?_
    rw [inst_ren_succ]
    exact .cons (.red .refl) g a.typed a (.nil (.red .refl))
  intro Y q
  exact (openLow P l).safe.here v path (endSort _ _ _) q

theorem expose (e : S) (A f d i : Tm S) (ρ : Nat → Nat) :
    ((ClosedReturn.body e A f d).ren (under ρ)).inst i =
    app (app (app i (pi (A.ren ρ) (sort e))) (f.ren ρ)) (d.ren ρ) := by
  have h (a : Tm S) : ((sh a).ren (under ρ)).inst i = a.ren ρ := by
    unfold sh
    rw [ren_ren, ← inst_ren_succ (a.ren ρ) i, ren_ren]
    rfl
  change app (app (app i (((sh _).ren (under ρ)).inst i))
    (((sh f).ren (under ρ)).inst i)) (((sh d).ren (under ρ)).inst i) = _
  rw [h, h, h]
  rfl

theorem bridgeUpper (r : Rules P e) (v : World P Γ)
    (x : Upper P Γ f (pi A (sort e))) (y : Upper P Γ d A) :
    Upper P Γ (bridge e A f d) (K e) := by
  have ht := anywhere (ClosedReturn.fixed r).2.2.1 v.valid
  have h := Subject.sound ht
  obtain ⟨s, ds⟩ := y.sorted
  have a := arrowUpper r v ds y.good
  refine bindUpper r h ?_ ?_ ?_
  · have i : D P (H e :: Γ) (var 0) (H e) := .start h
    have j : D P (H e :: Γ) (app (var 0) (sh (arr A (sort e))))
        (arr (sh (arr A (sort e))) (sh (arr A (sort e)))) :=
      .app (B := pi (var 0) (var 1)) i (.wk a.typed h)
    have l := Has.app (B := sh (sh (arr A (sort e)))) j (.wk x.typed h)
    rw [inst_ren_succ] at l
    exact .app (B := sort e) l (.wk y.typed h)
  · exact goodH r
  · intro Δ ρ m w l
    rw [expose]
    intro V p
    exact three r w.world (upperMove a w) (upperMove x w) rfl
      (upperMove y w) l p

theorem eliminate (r : Rules P e) (ok : Accepts P e) (v : World P Γ)
    (x : Upper P Γ f (pi A (sort e))) (y : Upper P Γ d A) :
    Alive P Γ (app f d) := by
  intro V path
  exact acceptsOpen r ok v (bridgeUpper r v x y) ((ClosedReturn.reveal e A f d).trans path)

end FrontierResearch.ClosedWorld
