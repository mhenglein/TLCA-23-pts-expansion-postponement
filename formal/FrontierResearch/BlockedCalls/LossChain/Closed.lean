import FrontierResearch.BlockedCalls.LossChain.Example

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
open FrontierResearch.Loop
open Delay (P)
open WrappedCalls.Projection
variable {Δ : List Term} {m T : Term}

/-- The C018 term returning a member of every type. The step on
    the recursive result is omitted here. -/
def anyTy := pi s (var 0)
def diagAny := lam U (arr (diag (var 0)) anyTy)
def callAny (c h : Term) := app (app (app c diagAny) h) (step c)
def inhabitant := callAny lemmaH
  (lam U (lam (app (sigma (var 0)) diagAny)
    (lam (diag (var 1)) (callAny (var 0) (var 1)))))

theorem inhabit : R P [] inhabitant anyTy ∧ FreeOfId inhabitant = true := by
  refine ⟨?_,rfl⟩
  apply Certify.sound (k := 31) ⟨fun h => .ax h,fun h => by cases h⟩
  rfl

private theorem add {σ : Nat → Term} (v : MapTo P .ordinary Δ [] σ)
    (d : D P Δ T s) : ∃ τ, MapTo P .ordinary (T :: Δ) [] τ := by
  let w := app inhabitant (T.sub σ)
  let τ : Nat → Term := fun n => Nat.casesOn n w σ
  have use : D P [] w (T.sub σ) := .app (Subject.sound inhabit.1) (transport d v)
  refine ⟨τ,v.valid,?_⟩
  intro i U k
  cases k with
  | zero => rw [sub_ren]; exact use
  | succ h => rw [sub_ren]; exact v.vars h

theorem close (d : D P Δ m T) : ∃ σ, MapTo P .ordinary Δ [] σ := by
  induction d with
  | ax _ => exact ⟨var,⟨fun x => .ax x,fun k => by cases k⟩,fun k => by cases k⟩
  | start t u | wk _ t _ u => obtain ⟨_,v⟩ := u; exact add v t
  | prod _ _ _ u _ | app _ _ u _ | conv _ _ _ _ u _ => exact u
  | abs _ _ _ u => exact u
  | reduce h => cases h

def ClosedRun :=
  ∃ Z : Nat → Term, ∀ i, D P [] (Z i) s ∧ ¬ Acc Project (Z i) ∧ Blocked (Z (i+1)) (Z i)

theorem closedTarget : (∃ Δ, Run P Δ (Loss P Δ)) ↔ ClosedRun := by
  constructor
  · rintro ⟨_,W,_,w⟩
    obtain ⟨Z,z⟩ := tail W w
    obtain ⟨σ,r⟩ := close (z 0).1
    refine ⟨fun i => (Z i).sub σ,?_⟩
    intro i
    obtain ⟨g,_,p,b⟩ := z i
    exact ⟨transport g r,fun h => p (reflectProject h),b.sub σ⟩
  rintro ⟨Z,z⟩
  exact somewhere.mpr ⟨[],Z,⟨_,(z 0).1⟩,fun i => (z i).2.2⟩

/-- One closed typed edge in the diagonal system is enough. -/
theorem oneEdge :
    (∃ Δ, Run P Δ (Loss P Δ)) ↔ ∃ m Y, D P [] m s ∧ Blocked Y m := by
  constructor
  · intro h
    obtain ⟨_,p⟩ := closedTarget.mp h
    exact ⟨_,_,(p 0).1,(p 0).2.2⟩
  rintro ⟨_,_,d,w⟩
  obtain ⟨_,_,F,_,p,_,q⟩ := fromBlocked d w
  exact ⟨_,F,⟨_,p⟩,q⟩

end FrontierResearch.BlockedCalls.LossChain
