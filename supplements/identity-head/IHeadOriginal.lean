import IHeadLift

namespace FrontierResearch.IdentityHead
open Tm Regular Root Uniqueness
open Spines (Spine feed renId changeH)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open ClosedWorld (K World Lower Upper)
open TwinStream (Head)
open WeakHead (Step)
universe u
variable {S : Type u} {P : Spec S} {e s : S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {σ : Nat → Tm S} {j : Nat}
  {X Y A B T U f d k i m n b a : Tm S} {xs : List (Tm S)}

open NormalTelescope (system)
open Spines (Future Safe)

theorem arrow (r : Rules P e) (x : R P Δ T (sort s))
    (g : Safe P (FirstGap.Lower P) Δ T (sort s)) :
    FirstGap.Upper P Δ (pi T (sort e)) (sort e) := by
  refine ⟨Subject.sound (UpperCall.piSort r x),
    ⟨_, Subject.sound ((valid x).sorts r.ax)⟩, ?_⟩
  intro Ξ ρ w args U p
  change Spine _ _ _ (sort e) args U at p
  cases p with
  | nil c =>
    refine changeH (ClosedWorld.arrowHandles r ?_) c
    intro X q
    obtain ⟨_, _, h, t, d⟩ := (g w).empty q
    change Red (sort s) _ at t
    cases t.fromSort
    exact ⟨_, _, h, d⟩
  | cons c => exact (ClosedWorld.disjoint c).elim

theorem originalCall (r : Rules P e) (v : Valid P .only Γ) (l : FirstGap.Lower P Γ i (H e))
    (h : Returns i) (u : Valid P .only Δ)
    (x : FirstGap.Upper P Δ (pi A (sort e)) (sort e))
    (y : FirstGap.Upper P Δ f (pi A (sort e))) (z : FirstGap.Upper P Δ d A) :
    Handles P Δ (app f d) (sort e) := by
  have g := x.1
  have ht := Subject.sound (anywhere (ClosedReturn.fixed r).2.2.1 u)
  have path : Spine P (FirstGap.Upper P) Δ (H e) [pi A (sort e), f, d] (sort e) := by
    refine .cons (.red .refl) ht g x ?_
    change Spine _ _ _ (pi _ ((pi A (sort e)).ren Nat.succ)) _ _
    refine .cons (.red .refl) (.prod g (.wk g g) (r.rule _)) y.1 y ?_
    rw [inst_ren_succ]
    exact .cons (.red .refl) g z.1 z (.nil (.red .refl))
  have t := (Alternating.openLow P l).2.2 (preserveLeft v u)
  rw [renId, renId] at t
  have p := UpperCall.moveList (preserveRight v u) path
  apply dropLeft v u
  intro V q
  exact t p ((Red.app (h.apply _ _).red .refl).trans q)

/-- Here "lower" has its original C033 meaning. The context only
    needs R validity. No assumption about recovery of declarations. -/
theorem originalEnough (r : Rules P e) (v : Valid P .only Γ)
    (l : FirstGap.Lower P Γ i (H e)) (h : Returns i) : EP P := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_, _, _, _, _, _, x, y, _, _, _, f, d, _, q, bad⟩ :=
    (UpperCall.criterion r).literal.mp no
  obtain ⟨_, _, p, _, j⟩ := originalCall r v l h (valid x) (arrow r x y) f d (.trans .beta q)
  exact bad ⟨_, p, _, j⟩

def OriginalProduct (P : Spec S) (e : S) :=
  ∃ Γ i X a A B, Valid P .only Γ ∧ FirstGap.Lower P Γ i (H e) ∧
    Red (app (app i X) a) (pi A B)

theorem original (r : Rules P e) : EP P ↔ OriginalProduct P e := by
  constructor
  · intro ep
    have z := ClosedReturn.fixed r
    have v := (ClosedWorld.empty P).valid
    refine ⟨[], identity e, sort e, H e, sort e, pi (var 0) (var 1), v,
      Alternating.close P ⟨Subject.sound z.2.2.2, ⟨_, Subject.sound z.2.2.1⟩, ?_⟩,
      .trans (.app .beta .refl) .beta⟩
    intro Δ ρ w xs T p
    exact (Spines.necessary ep).reflect (Subject.sound z.2.2.2) w (p.mono (fun y => y.1))
  · rintro ⟨_, _, _, _, _, _, v, l, z⟩
    exact originalEnough r v l (ofProduct r (Alternating.openLow P l).1 z)

theorem universalOriginal : (∀ (I : Type u) (Q : Spec I), EP Q) ↔ OriginalProduct system none :=
  ClosedWorld.globalEP.trans (original NormalTelescope.rules)

theorem starOriginal : EP Delay.P ↔ OriginalProduct Delay.P () :=
  original NormalTelescope.starRules

end FrontierResearch.IdentityHead
