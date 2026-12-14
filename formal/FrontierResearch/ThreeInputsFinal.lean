import FrontierResearch.ThreeInputsTests

namespace FrontierResearch.ThreeInputs
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules anywhere seven finish)
open HeadCall (CanType)
open TwinStream (Head)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e t : S} {B U W I : Tm S}
  {u v a b c d g h n r x y : Tm S} {j k l lo : Nat}

def One (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {Γ U}, lo < Γ.length → R P Γ U (sort e) → Head U (sh (sh (seven e))) →
    R P Γ (jump e U) (sort e) → CanType P Γ (finish e)

theorem necessary (h : EP P) : One P e lo := by
  intro Γ U _ _ _ y
  exact ⟨_, Repair.exactSort (Repair.drop
    (h _ _ _ (Subject.reduction (Subject.sound y) (alone e U).red)))⟩

theorem Jump.reject (r : Rules P e) (j : Jump P e Γ U W) (l : lo < Γ.length) : ¬ One P e lo := by
  intro h
  have x := Has.wk (NormalTelescope.checkSorted (P := P) (e := e) r j.precursor)
    j.declaration
  have d := Has.wk (Has.wk j.precursor j.declaration) x
  exact j.after ⟨_, .refl, h (Γ := Penultimate.endWith Γ W U e) (by
    simp [Penultimate.endWith]; omega) d ((j.endpoint.ren _).ren _) j.before⟩

theorem yes (r : Rules P e) (h : EP P) :
    Test P e lo (runDirect e) ∧ Test P e lo (result e) ∧ One P e lo :=
  ⟨needed h (fun x => .app (B := sort e) x (anywhere (PredicateBinder.both r).2 (valid x))),
    needed h (resultTy r), necessary h⟩

theorem no (r : Rules P e) (u : Failure P e lo) :
    ¬ (Test P e lo (runDirect e) ∨ Test P e lo (result e) ∨ One P e lo) := by
  obtain ⟨_, _, _, l, _, d, _, _, j⟩ := u
  rcases d with ⟨x, v, ⟨_, eq⟩, k, g, t⟩
  rw [eq] at x v k g
  rintro (a | b | c)
  · exact t (a l v x k)
  · exact t (b l v x g)
  · exact j.reject r l c

theorem testsUniversal (lo : Nat) :
    let EPall := ∀ (I : Type u) (Q : Spec I), EP Q
    let P := NormalTelescope.system
    (EPall ↔ Test P none lo (runDirect none)) ∧
    (EPall ↔ Test P none lo (result none)) ∧ (EPall ↔ One P none lo) := by
  have y := fun h => yes (lo := lo) NormalTelescope.rules (NormalTelescope.systemEP.{u} h)
  have n := fun h => no NormalTelescope.rules ((universal.{u} lo).mp h)
  exact ⟨⟨fun h => (y h).1, fun a => Classical.byContradiction fun h => n h (.inl a)⟩,
    ⟨fun h => (y h).2.1, fun b => Classical.byContradiction fun h => n h (.inr (.inl b))⟩,
    ⟨fun h => (y h).2.2, fun c => Classical.byContradiction fun h => n h (.inr (.inr c))⟩⟩

theorem testsStar (lo : Nat) :
    let P := Delay.P
    (EP P ↔ Test P () lo (runDirect ())) ∧
    (EP P ↔ Test P () lo (result ())) ∧ (EP P ↔ One P () lo) := by
  have y := fun h => yes (lo := lo) NormalTelescope.starRules h
  have n := fun h => no NormalTelescope.starRules ((star lo).mp h)
  exact ⟨⟨fun h => (y h).1, fun a => Classical.byContradiction fun h => n h (.inl a)⟩,
    ⟨fun h => (y h).2.1, fun b => Classical.byContradiction fun h => n h (.inr (.inl b))⟩,
    ⟨fun h => (y h).2.2, fun c => Classical.byContradiction fun h => n h (.inr (.inr c))⟩⟩

end FrontierResearch.ThreeInputs
