import FrontierResearch.ThreeInputsPack

namespace FrontierResearch.ThreeInputs
open Tm Regular
open NormalTelescope (Rules Tel Supply prod closedRen closeProd anywhere abs seven sevenNF
  closeAbs)
open NormalReturn (arr)
open HeadCall (CanType)
open ExtraArgument.Fixed (NF)
open ClosedReturn (identity run)
open Penultimate (Seed)
open TwinStream (Head)
open PredicateBinder (base testTy)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e t : S} {A : Tm S}
  {u v b c d f h m n r z : Tm S} {σ : Nat → Tm S} {j k : Nat}

def openFn (e : S) (Z : List (Tm S)) (σ : Nat → Tm S) :=
  lam (prod Z (sort e)) (run Z σ)

theorem openTyped (r : Rules P e) (z : Tel P Z) (d : Supply P Z Γ σ) :
    R P Γ (openFn e Z σ) (arr (prod Z (sort e)) (sort e)) ∧ NF (openFn e Z σ) := by
  have t := closeProd r z (z.valid.sorts r.ax)
  have u := anywhere t d.valid
  have j := Has.start u
  rw [closedRen t] at j
  exact ⟨.abs ((d.up u).use t j) (sortArrow r u),
    .lam (z.normalProd .sort) ((d.up u).neutral 0).1⟩

theorem openHead (r : Rules P e) (h : Seed P e Z Γ σ) :
    Head (app (openFn e Z σ) (abs Z (seven e))) (seven e) := by
  refine .cons .root ?_
  rw [ClosedReturn.runInst]
  exact (Penultimate.pair r h.tel h.blocks.supply h.sorted h.same).fst

def input (e : S) (Z : List (Tm S)) (σ : Nat → Tm S) :=
  pack e (prod Z (sort e)) (openFn e Z σ) (abs Z (seven e))

def result (e : S) (m : Tm S) := spine (identity e) (arr (testTy e) (sort e)) (evalArg e) m

theorem first (e : S) (A f b : Tm S) :
    Head (spine (identity e) A f b) (app f b) :=
  .cons (.left (.left .root)) (.cons (.left .root) .nil)

structure Data (P : Spec S) (e : S) (Γ : List (Tm S)) (m : Tm S) : Prop where
  has : R P Γ m (testTy e)
  normal : NF m
  lam : ∃ c, m = Tm.lam (base e) c
  direct : Head (app m (PredicateBinder.after e)) (seven e)
  via : Head (result e m) (seven e)
  loss : ¬ CanType P Γ (seven e)

theorem data (r : Rules P e) (h : Seed P e Z Γ σ) : Data P e Γ (input e Z σ) := by
  have u := h.tel.valid.sorts r.ax
  have d := h.blocks.supply
  obtain ⟨k, n⟩ := openTyped r h.tel d
  have v := openHead r h
  exact ⟨packTy r (anywhere (closeProd r h.tel u) d.valid) k
      (anywhere (closeAbs r h.tel h.sorted u) d.valid),
    packNF e (h.tel.normalProd .sort) n (h.tel.normalAbs (sevenNF e)), ⟨_, rfl⟩,
    (plain _ _ _ _).trans v, (first _ _ _ _).trans ((encoded _ _ _ _).trans v), h.lost⟩

end FrontierResearch.ThreeInputs
