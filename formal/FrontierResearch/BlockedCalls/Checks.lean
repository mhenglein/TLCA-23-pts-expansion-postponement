import FrontierResearch.BlockedCalls.Projection
import FrontierResearch.WrappedCalls.Loop

namespace FrontierResearch.BlockedCalls
open Tm TwinStream HeadFrame WrappedCalls.Supply
universe u

/-- Just the visible mismatch, forgetting the missing record. -/
def Mismatch {S : Type u} (Y m : Tm S) :=
  Ready Y ∧ ∃ x z L b D E, Head m x ∧ AtSupply L b Y x z ∧ Ready z ∧
    Hit 0 b ∧ Head L (pi D E) ∧ Ready E ∧ Different E Y

theorem mismatch {S : Type u} {P : Spec S} {Γ : List (Tm S)} {Y m : Tm S}
    (h : Loss P Γ Y m) : Mismatch Y m := by
  obtain ⟨_,_,_,_,k,w,v,_,_,q⟩ := h
  obtain ⟨_,_,_,s,_,_,_,⟨_,_,f,_⟩,t⟩ := q.compare
  exact ⟨q.ready,_,_,_,_,_,_,k,w,v,q.trigger,s,⟨_,_,f⟩,t⟩

open WrappedCalls.Projection WrappedCalls.Descent

theorem criterion {S : Type u} {P : Spec S} (h : Universal P Mismatch) :
    Universal P Blocked := by
  apply (noEdge _).mpr
  intro Γ m T Y d b
  obtain ⟨_,_,W,_,t,_,p⟩ := fromBlocked d b
  suffices ∀ x, Acc Mismatch x → ∀ i, W i ≠ x from this _ (h t) 0 rfl
  intro x v
  induction v with
  | intro x _ ih =>
    rintro i rfl
    exact ih _ (mismatch (p i)) (i+1) rfl

open Loop (Term s arr)
open Delay (P)
open WrappedCalls.Checks
open WrappedCalls.Loop (atIndex)

/-- The old typed loop really does have infinitely many supplies.
    The displayed edge is not Blocked. -/
theorem loop (i : Nat) :
    R P [] (atIndex 0) s ∧ Need (atIndex (i+1)) (atIndex i) ∧
    Acc Project (atIndex i) ∧ ¬ Blocked (atIndex (i+1)) (atIndex i) ∧
    (∀ X, Move false X (atIndex i) → X = base) ∧
    (∀ X, ¬ Move false X base) := by
  obtain ⟨a,b⟩ := WrappedCalls.Loop.rejected i
  exact ⟨WrappedCalls.Loop.seedTyped,WrappedCalls.Loop.endless i,a,b,
    (WrappedCalls.Loop.stops false i).2⟩

private theorem first (n : Nat) :
    Head (finite (n+1)) (pi s (DescentTest.family (n+1)).T) := by
  let l := DescentTest.family n
  refine .cons .root ?_
  change Head ((pi Delay.star ((Stream.test l.W l.B).ren Nat.succ)).inst (Stream.ident l.W)) _
  rw [Stream.contractPi l.x l.y]
  exact .nil

def finiteCodomain (n : Nat) := pi s (DescentTest.family n).B

theorem unequal (n : Nat) : Different (finiteCodomain (n+1)) (finite (n+1)) ∧
    Red (finiteCodomain (n+1)) (pi s (DescentTest.family (n+1)).T) := by
  refine ⟨?_,.pi .refl (DescentTest.family (n+1)).q⟩
  intro A B C F h k ρ e
  rw [same h (Head.nil (m := finiteCodomain (n+1))) rfl rfl,
      same k (first n) rfl rfl] at e
  cases e

/-- Arbitrarily many mismatches, each with a real matching
    selection. The exposed receiver product even reduces to the
    supplied product. These examples are accessible for Need. -/
theorem finiteMismatch (n : Nat) :
    R P [] (finite (n+2)) s ∧ Acc Need (finite (n+2)) ∧
    Mismatch (finite (n+1)) (finite (n+2)) ∧
    Move true (finite (n+1)) (finite (n+2)) ∧
    Acc Blocked (finite (n+2)) := by
  let l := DescentTest.family (n+1)
  obtain ⟨d,_,a⟩ := down (n+2)
  refine ⟨d,a,?_,(finiteSteps (n+1)).1.2,ofNeed a⟩
  refine ⟨(down (n+1)).2.1,_,_,_,_,_,_,.nil,.root,?_,?_,.nil,⟨_,_,.nil⟩,(unequal n).1⟩
  · change Ready ((pi Delay.star ((Stream.test l.W l.B).ren Nat.succ)).inst (Stream.ident l.W))
    rw [Stream.contractPi l.x l.y]
    exact ⟨_,_,.nil⟩
  · exact .cod (.cod (.right (.body .here)))

/-- Equality of the reached products is strictly more permissive
    than the first round's one-way path test. -/
theorem opposite :
    R P [] (ex longer) s ∧ Via base (ex longer) ∧
    ¬ Call true base (app (app (ident longer) (var 0)) s) := by
  refine ⟨convertible.1,⟨longer,⟨_,_,.nil,.inr (.inr (.inl (.wrap .here)))⟩,?_⟩,
    convertible.2.2.2.2⟩
  intro A B h
  rw [same h (Head.nil (m := base)) rfl rfl]
  exact ⟨var,by rw [sub_id]; exact .cons .root .nil⟩

/-- Conversion alone need not give even the instance test. This
    strict example lives in a single product. -/
def expanded := pi s (app (ident s) s)

theorem conversionOnly :
    R P [] (ex expanded) s ∧ Red expanded base ∧
    Move false base (ex expanded) ∧ ¬ Via base (ex expanded) := by
  refine ⟨Certify.certificate (k := 18) rfl,.pi .refl .beta,
    ⟨_,_,.nil,.inr (.inr (.inl ⟨rfl,.inr ⟨_,.here,by intro h; cases h⟩⟩))⟩,?_⟩
  rintro ⟨Y,⟨_,_,k,q⟩,z⟩
  rw [same k (Head.nil (m := ex expanded)) rfl rfl] at q
  obtain ⟨σ,p⟩ := z _ _ .nil
  have e : Y = expanded := by
    simp only [ex,expanded,base,arr,s,ident,ren,Report,or_false,false_or] at q
    rcases q with q|q|q
    · cases q with
      | direct u => simp [Demand.Uses] at u
      | wrap w =>
        cases w with
        | here => rfl
        | right u => cases u
        | left u =>
          cases u with
          | right v => cases v
          | left v =>
            cases v with
            | body j => cases j
            | ann j =>
              cases j with
              | dom v => cases v
              | cod v =>
                cases v with
                | right v => cases v
                | left v => cases v with | body v => cases v | ann v => cases v
    · cases q with | direct h => cases h | wrap w => cases w
    · cases q with | direct h => cases h | wrap w => cases w
  rw [e] at p
  cases p with | cons j _ => cases j

end FrontierResearch.BlockedCalls
