import FrontierResearch.ThreeInputsInput

namespace FrontierResearch.ThreeInputs
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules closedRen anywhere seven sevenNF)
open HeadCall (CanType Recover)
open ExtraArgument.Fixed (NF)
open TwinStream (Head)
open PredicateBinder (testTy new)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e t : S} {A B X : Tm S}
  {u a b f g h m r w x y : Tm S} {j k : Nat}

/-- Normal call and normal product. The raw return has R sort e.
    A particular normal endpoint lacks every R assignment. -/
structure Call (P : Spec S) (e : S) (Γ : List (Tm S)) (f A B a : Tm S) : Prop where
  term : NF (app f a)
  argument : ∃ X b, a = lam X b
  type : NF (pi A B)
  form : R P Γ (pi A B) (sort e)
  fn : R P Γ f (pi A B)
  arg : R P Γ a A
  value : R P Γ (app f a) (B.inst a)
  sorted : R P Γ (B.inst a) (sort e)
  head : Head (B.inst a) (sh (seven e))
  loss : ¬ Recover P Γ (sh (seven e))

theorem Call.notEP (w : Call P e Γ f A B a) : ¬ EP P := by
  intro h
  have x := Subject.reduction (Subject.sound w.sorted) w.head.red
  exact w.loss ⟨_, .refl, _, Repair.exactSort (Repair.drop (h _ _ _ x))⟩

theorem noShift (x : R P Γ A (sort e)) (k : ¬ CanType P Γ (seven e)) :
    ¬ Recover P (A :: Γ) (sh (seven e)) := by
  intro t
  obtain ⟨_, u, y⟩ := ContextForce.drop (valid x) t
  cases (sevenNF e).frozen u
  exact k y

def Direct (P : Spec S) (e : S) (Γ : List (Tm S)) (m : Tm S) :=
  Call P e (new e :: Γ) (var 0) (testTy e) (app (var 0) (sh (PredicateBinder.after e))) (sh m)

theorem Data.directCall (u : Data P e Γ m) (r : Rules P e) : Direct P e Γ m := by
  have a := PredicateBinder.newSort r
  have b := anywhere a (valid u.has)
  have j := Has.start b
  rw [closedRen a] at j
  have t := Has.wk u.has b
  rw [closedRen (PredicateBinder.testSort r)] at t
  have eq : (app (var 0) (sh (PredicateBinder.after e))).inst (sh m) =
      app (sh m) (PredicateBinder.after e) := by
    change app (sh m) (((PredicateBinder.after e).ren Nat.succ).inst (sh m)) = _
    rw [inst_ren_succ]
  refine ⟨.app .var (u.normal.ren _) (by intro _ _ g; cases g), ?_,
    (PredicateBinder.normal e).2.2.2, anywhere a (valid j), j, t, .app j t,
    ?_, ?_, noShift b u.loss⟩
  · obtain ⟨_, eq⟩ := u.lam
    rw [eq]; exact ⟨_, _, rfl⟩
  · rw [eq]
    exact .app (B := sort e) t (anywhere (PredicateBinder.both r).2 (valid j))
  · rw [eq]
    have h := u.direct.ren Nat.succ
    rw [ren, closedRen (PredicateBinder.both r).2] at h
    exact h

end FrontierResearch.ThreeInputs
