import FrontierResearch.BlockedCalls.Outgoing
import FrontierResearch.BlockedCalls.Indexed

namespace FrontierResearch.BlockedCalls
open Tm TwinStream Regular FrontierResearch.Loop
open WrappedCalls.Projection WrappedCalls.Supply
open WrappedCalls.Loop (C H atIndex op run fixed ignored)
open Delay (P)

theorem indexedChecked {b : Term} (g : D P [] (lam s b) (arr s s)) (c : Clean b)
    (v : Acc Project b) (h : Checked b) (i : Nat) :
    Checked ((program i).inst (lam s b)) :=
  outgoing program (Subject.sound seed.1) seed.2 unfolding g c v h i

private theorem indexEq (i : Nat) : (program i).inst op = atIndex i := by
  have c : (C i).inst op = C i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [C,step,inst,sub,sub_ren_succ] at *
      rw [ih]
      rfl
  have h : (openH i).inst op = H i := by
    clear c
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [H,openH,plus,inst,sub,sub_ren_succ] at *
      rw [ih]
      rfl
  simp only [atIndex,program,call,step,inst,sub,sub_ren_succ] at *
  rw [c,h]
  rfl

private theorem silentPrefix (i : Nat) : Silent (atIndex i) (run (atIndex (i+1))) := by
  have no : FreeOfId (program i) = true := by
    induction i with
    | zero => exact seed.2
    | succ j ih => exact (Bool.and_eq_true _ _).mp (freeHead ih (unfolding j)) |>.2
  have p : Silent ((program i).inst op) (app op ((program (i+1)).inst op)) := by
    apply throughFree (unfolding i) no
    intro Y e
    cases e
  rw [indexEq,indexEq] at p
  have trans : ∀ {x y z : Term}, Silent x y → Silent y z → Silent x z := by
    intro x y z k q
    induction k with
    | nil => exact q
    | cons w e _ ih => exact .cons w e (ih q)
  apply trans p
  apply Silent.cons Feed.root
  · intro Y e
    cases e
  change Silent ((run (var 0)).inst _) _
  simp only [run,WrappedCalls.Loop.discard,arr,inst,sub,sub_ren_succ]
  exact .nil

/-- The only supply on the whole prefix is the displayed one.
    This loop has no active edge, hence no blocked edge at all. -/
theorem completeLoop (i : Nat) :
    (∀ Y, Need Y (atIndex i) ↔ Y = atIndex (i+1)) ∧
    (∀ Y, ¬ Active Y (atIndex i)) ∧ Acc Blocked (atIndex i) := by
  have unique : ∀ Y, Need Y (atIndex i) ↔ Y = atIndex (i+1) := by
    intro Y
    constructor
    · intro w
      obtain ⟨_,_,_,p,g,_⟩ := (silentPrefix i).need w
      cases p with
      | nil => cases g with | root => rfl | left t => cases t
      | cons t p =>
        cases t with
        | left t => cases t
        | root =>
          change Head fixed _ at p
          cases p with | nil => cases g | cons u _ => cases u
    rintro rfl
    exact WrappedCalls.Loop.endless i
  have no : ∀ Y, ¬ Active Y (atIndex i) := by
    intro Y e
    cases (unique Y).mp e.need
    obtain ⟨_,_,_,p,g,_⟩ := (silentPrefix i).active e
    cases p with
    | nil => cases g with | root h => exact ignored i (.root h) | left t => cases t
    | cons t p =>
      cases t with
      | left t => cases t
      | root =>
        change Head fixed _ at p
        cases p with | nil => cases g | cons u _ => cases u
  exact ⟨unique,no,.intro _ fun _ h => (no _ h.1).elim⟩

end FrontierResearch.BlockedCalls
