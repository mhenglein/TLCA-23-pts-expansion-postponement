import FrontierResearch.IdentityMapTest
import FrontierResearch.SortArgumentControl

namespace FrontierResearch.IdentityMap
open Tm Regular ContextStep SortWitness
open HeadCall (CanType)
open PairWitness (box hide)
open SortArgument (five)
open Universal (Ω)
open Erasing (e)
open TypedDiamond.Control (A)

def left := box none A
def right := hide none e e e

theorem apart : Conv left right ∧ ¬ Red left right ∧ ¬ Red right left := by
  refine ⟨PairWitness.join _ _ (.beta (b := e)),?_,?_⟩
  · intro r
    obtain ⟨_,_,eq,_⟩ := r.pi_inv
    cases eq
  · intro r
    have h : TwinStream.Head right (box none e) :=
      .cons (PairWitness.root none e e e) .nil
    obtain ⟨_,_,eq,_,l⟩ := (h.factor r).pi_inv
    cases eq
    cases l.fromSort

/-- Both inputs are strict expansions of e → e. All premises of the
    fixed test hold. Its body has no typing under the original domain. -/
theorem control :
    let Γ := [abstracted right,F none]
    let Δ := [image none right]
    let I := sh (abstracted left)
    R Ω Γ I e ∧ NoPi I ∧
    CanType Ω (NormalIdentity.checker none I :: Γ) (SortedBody.probe none (var 0)) ∧
    MapTo Ω .only Γ Δ (specialize none) ∧
    (¬ CanType Ω (I :: Γ) (five none)) ∧
    CanType Ω (I.sub (specialize none) :: Δ) (five none) ∧
    R Ω Δ (five none) (pi e e) := by
  obtain ⟨w,i,_⟩ := SortArgument.Control.inhabited
  have s : R Ω [] e e := .ax trivial
  have v : R Ω [] left e := .prod s (.wk i s) trivial
  obtain ⟨u,n,c⟩ := source (e := none) trivial trivial v w apart.1
  refine ⟨u,n,⟨_,c⟩,exactMap trivial trivial w,?_,?_,?_⟩
  · rintro ⟨_,d⟩
    exact unavailable n d
  · rw [acts]
    exact after trivial trivial i w
  · have t := (formed (e := none) trivial trivial w).2
    have z := Has.wk s t
    have l : Red (image none right) (pi e e) :=
      .trans (.beta (b := var 0)) (.beta (b := pi e e))
    have g : R Ω [image none right] (SortArgument.call none) e :=
      .app (B := e) (.reduce rfl (.start t) (l.ren Nat.succ)) z
    exact .abs (.wk g z) (.prod (u := none) z (.wk z z) trivial)

end FrontierResearch.IdentityMap
