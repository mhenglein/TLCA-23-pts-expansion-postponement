import FrontierResearch.BlockedCalls.Pure

namespace FrontierResearch.BlockedCalls
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent
variable {s : S}

private theorem sortArgument (d : D P (sort s :: Γ) b T) (c : Clean b) :
    Input (lam (sort s) b) := by
  have stop : Acc Project (sort s) := by
    constructor
    rintro _ ⟨_,_,h,_⟩
    cases h with | cons e _ => cases e
  constructor
  · intro Y q
    rcases q with w|w|w
    · cases w with
      | direct => exact stop
      | wrap k =>
        obtain ⟨⟨_,_,p⟩,_⟩ := k.ready d (.zero (A := sort s))
        cases p with | cons g _ => cases g
    · cases w
    exact c _ w
  intro Y e
  cases e
  exact stop

private theorem runInput (d : D P (L :: Γ) m T) (u : FreeOfId m = true)
    (g : D P Γ a L) (p : Input a) : Typed P (m.inst a) ∧ Input (m.inst a) := by
  have h := transportClean d (cleanOfFree d u) (singleImage g p)
  refine ⟨⟨_,_,instantiate d g⟩,h,?_⟩
  intro Y k
  cases m with
  | var i =>
    cases i with
    | zero => exact p.2 _ k
    | succ => cases k
  | lam L b =>
    obtain ⟨_,j⟩ := Tm.lam.inj k
    cases (fresh (single a)).fixed j
    have e := (Bool.and_eq_true _ _).mp u |>.2
    cases e
  | _ => cases k

theorem unfolded (U : Nat → Tm S) (d : D P (L :: Γ) (U 0) T)
    (u : FreeOfId (U 0) = true)
    (next : ∀ i, Head (U i) (app (var 0) (U (i+1)))) :
    ∀ i, (∃ Z, D P (L :: Γ) (U i) Z) ∧ FreeOfId (U i) = true := by
  intro j
  induction j with
  | zero => exact ⟨⟨_,d⟩,u⟩
  | succ j ih =>
    obtain ⟨⟨_,h⟩,r⟩ := ih
    cases view (Subject.reduction h (next j).red) with
    | app _ a _ => exact ⟨⟨_,a⟩, (Bool.and_eq_true _ _).mp (freeHead r (next j)) |>.2⟩

theorem engineInput (U : Nat → Tm S) (d : D P (L :: Γ) (U 0) T)
    (u : FreeOfId (U 0) = true)
    (next : ∀ i, Head (U i) (app (var 0) (U (i+1))))
    (g : D P Γ (lam (sort s) b) L) (c : Clean b) (i : Nat) :
    FreeOfId (U i) = true ∧ Typed P ((U i).inst (lam (sort s) b)) ∧
      Input ((U i).inst (lam (sort s) b)) := by
  obtain ⟨⟨_,e⟩,w⟩ := unfolded U d u next i
  cases view g with
  | abs x _ _ => exact ⟨w,runInput e w g (sortArgument x c)⟩

/-- An arbitrary recursive program, open in the operator f. Every
    unfold must display f applied to the next program by head steps.
    It suffices to check the seed for typing and absence of identities.
    The handler can have identities, including at its abstract input. -/
theorem engine (U : Nat → Tm S) (d : D P (L :: Γ) (U 0) T)
    (u : FreeOfId (U 0) = true)
    (next : ∀ i, Head (U i) (app (var 0) (U (i+1))))
    (g : D P Γ (lam (sort s) b) L) (c : Clean b) (v : Acc Project b) :
    ∀ i, Acc Project ((U i).inst (lam (sort s) b)) := by
  cases view g with
  | abs x _ _ =>
    let f := lam (sort s) b
    refine handlers (P := P) (fun i => (U i).inst f) (fun _ => b)
      (fun _ => ⟨_,_,_,x⟩) (fun _ => v) ?_ ?_
    · exact fun i => (engineInput U d u next g c (i+1)).2
    intro i
    have k : Head ((U i).inst f) (app f ((U (i+1)).inst f)) := mapHead (next i) (single f)
    suffices ∀ {m n : Tm S}, Head m n → ∀ {z}, WeakHead.Step n z →
        ∃ t, WeakHead.Step m t ∧ Head t z from this k .root
    intro m n h z t
    cases h with
    | nil => exact ⟨_,t,.nil⟩
    | cons j w => exact ⟨_,j,w.trans (.cons t .nil)⟩

end FrontierResearch.BlockedCalls
