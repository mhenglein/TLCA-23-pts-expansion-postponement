import FrontierResearch.NormalLossCriterion

namespace FrontierResearch.NormalLoss
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (prod feed checkNF)
open TwoActual (Input Seed top call feedDev box sample eligible)
open ClosedReturn (H identity Long)
open Delay (advance)
open DependentDomain (fixed)
open LambdaInput (Cofinal)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e t : S} {I E g b d m n : Tm S}
  {σ : Nat → Tm S} {i j k l lo : Nat}

theorem boxNormal (v : Input P e Z E σ) (n : NF I) (w : NF m) (lo : Nat) :
    NF (box e lo (prod Z E) I m) :=
  .pi (.pi (v.tel.normalProd v.normal) (.pi (checkNF e n)
    (.app .var ((NF.lam NF.sort (w.ren _)).ren _) (by intro _ _ h; cases h))))
    (TwoActual.finish v.rules lo).2

theorem constant (n : NF m) (k : Nat) : advance k m = m := by
  induction k with
  | zero => rfl
  | succ _ i => rw [advance, fixed n, i]

theorem callNormal (v : Input P e Z E σ) (k : Nat) :
    NF (advance (k+1) (call Z E σ)) := by
  rw [advance, call, feedDev v.args (by intro _ _ h; cases h)]
  change NF (advance k (feed Z σ (var 0)))
  rw [constant (v.args.neutral 0).1]
  exact (v.args.neutral 0).1

theorem shiftNormal (v : Seed P e m) (n : NF (advance k (top e m))) (lo : Nat) :
    NF (advance (7+k) (top e (TwoActual.next e lo m))) := by
  change NF (advance (7+k) (sample e lo [H e] m (Tm.single (identity e))))
  rw [show 7+k = 6+(k+1) by omega, v.input.shift, advance, v.input.seven]
  exact boxNormal v.input n (callNormal v.input k) lo

theorem shift (v : Seed P e m) (g : Edge P e k m) (lo : Nat) :
    Edge P e (7+k) (TwoActual.next e lo m) := by
  refine ⟨v.delay lo g.1, ?_, ?_⟩
  · rw [Nat.add_assoc]
    exact shiftNormal v g.2.1 lo
  · rw [Nat.add_assoc]
    exact (v.after lo _).2.mpr g.2.2

theorem repeatShift (v : Seed P e m) (g : Edge P e k m) (lo j : Nat) :
    ∃ b, Seed P e b ∧ Edge P e (7*j+k) b := by
  induction j with
  | zero => exact ⟨_, v, by simpa⟩
  | succ j i =>
    obtain ⟨_, x, y⟩ := i
    rw [show 7*(j+1)+k = 7+(7*j+k) by omega]
    exact ⟨_, x.again lo, shift x y lo⟩

def Restricted (P : Spec S) (e : S) (lo k : Nat) :=
  ∃ m, Seed P e m ∧
    Long P e lo (TwoActual.domain e [H e] m) (TwoActual.run e [H e] m)
      (TwoActual.fn e lo [H e] m (Tm.single (identity e))) ∧
    eligible P e lo [H e] m (Tm.single (identity e)) ∧
    Edge P e k (TwoActual.next e lo m)

theorem restricted (v : Seed P e m) (g : Edge P e k m) (lo j : Nat) :
    Restricted P e lo (7+(7*j+k)) := by
  obtain ⟨b, x, y⟩ := repeatShift v g lo j
  have l : ¬ Cofinal P [] (b.inst (identity e)) := by
    intro d
    have t : Cofinal P [] (top e b) := d.back .beta
    exact TwoActual.noSort.mp y.2.2 (t (Budget.later (Nat.zero_le _) _))
  exact ⟨_, x, x.input.long lo, x.input.narrow l lo, shift x y lo⟩

end FrontierResearch.NormalLoss
