import FrontierResearch.BlockedCalls.LossChain.Transport

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

private def Products (m : Tm S) :=
  ∀ A B, Head m (pi A B) → ∀ C F, Coat (pi C F) (pi A B) → Book (pi C F)

private def Recorded (m : Tm S) := ∀ y, Report y m → Products y

private theorem unmark {Z : Tm S} (h : Head Z X) (t : Products Z) (k : Coat L X)
    (j : Head L (pi A B)) : Book (pi A B) := by
  obtain ⟨_,p,v⟩ := k.head j
  cases v with
  | pi a b => exact t _ _ (h.trans p) _ _ (.pi a b)

private theorem oldRequests {Z W : Tm S} (k : Coat L X) (v : Coat b Y) (h : Head Z X)
    (t : Recorded (lam Z Y)) (r : Want true L b W) (j : Head W (pi A B)) :
    Book (pi A B) := by
  cases r with
  | direct u => exact unmark h (t Z (.inl (.direct (v.direct u)))) k j
  | wrap w =>
    obtain ⟨_,p,q⟩ := v.wrap w
    exact unmark .nil (t _ (.inl (.wrap p))) q j

private theorem quiet (q : QuietBody b) : ¬ Hit 0 b := by
  have k := q var
  have e : lift (var : Nat → Tm S) = var := by funext i; cases i <;> rfl
  rwa [e,sub_id] at k

private theorem reportMark {s : S} {K H F Z : Tm S} :
    Report Z (markType s K H Z F X) :=
  .inl (.inr (.inr (.inr (.inl (.direct (.inr (.inl rfl)))))))

private theorem recover (k : Coat m n) (r : ∀ y, Report y n → Products y) : Book m := by
  induction k with
  | var => exact .var
  | sort => exact .sort
  | app _ _ u v => exact .app (u (fun y h => r y (.inl h))) (v (fun y h => r y (.inr h)))
  | pi _ _ u v => exact .pi (u (fun y h => r y (.inl h))) (v (fun y h => r y (.inr h)))
  | plain k l q u v =>
    exact .lam (u (fun y h => r y (.inr (.inl h)))) (v (fun y h => r y (.inr (.inr h))))
      (fun _ w _ _ j => oldRequests k l .nil r w j) (fun g => (quiet q g).elim)
  | @tag L b X Y D₀ E A B Z K H F s k l _ d e z u v _ =>
    refine .lam (u (fun y h => r y (.inr (.inl (.inr h))))) (v (fun y h => r y (.inr (.inr h))))
      (fun _ w _ _ j => oldRequests k l eraseMark r w j) ?_
    intro _ D E' h C G j
    cases same h d rfl rfl
    rw [same j e rfl rfl]
    cases z with
    | pi a b =>
      exact r _ (.inr (.inl reportMark)) _ _ .nil _ _ (.pi a b)

/-- If the translated term is Project-accessible, we can build the
    full record for the original first product. -/
theorem coverage (k : Coat m n) (r : Ready m) (a : Acc Project n) : Covered m := by
  have p : Products n := by
    clear k r
    induction a with
    | intro x _ ih =>
      intro A B j C F v
      exact recover v (fun y h => ih y ⟨_,_,j,h⟩)
  obtain ⟨_,_,h⟩ := r
  exact ⟨_,_,h,unmark .nil p k h⟩

/-- One translated supply witnesses the original Blocked predicate. -/
theorem blocked (g : Loss P Γ Y m) (k : Coat m n) :
    ∃ Z, Blocked Z n ∧ Coat Y Z := by
  obtain ⟨_,_,_,_,p,q,r,_,_,w⟩ := g
  obtain ⟨_,j,c⟩ := k.head p
  obtain ⟨Z,V,f,x,y⟩ := c.supply q w.trigger
  exact ⟨Z,⟨⟨x.ready w.ready,_,_,j,f,y.ready r⟩,
    fun a => w.missing (coverage x w.ready a)⟩,x⟩

end FrontierResearch.BlockedCalls.LossChain
