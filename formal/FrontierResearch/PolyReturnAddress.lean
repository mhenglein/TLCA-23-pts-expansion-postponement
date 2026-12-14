import FrontierResearch.PolyReturnProject

namespace FrontierResearch.PolyReturn
open Tm Regular
open NormalReturn (arr)
universe u
variable {S : Type u} {e : S} {A B g a : Tm S} {ρ : Nat → Nat} {i j k l : Nat}
  {path : List Bool}

/-- Prefer a codomain address whenever one exists. -/
def address : Tm S → Nat → Option (List Bool)
  | var j, i => if j = i then some [] else none
  | pi A B, i =>
    match address B (i+1) with
    | some u => some (true::u)
    | none => (address A i).map (false :: ·)
  | _, _ => none

theorem address.tip (h : address B i = some path) : Tip path i B := by
  induction B generalizing path i with
  | var j =>
    simp only [address] at h
    split at h
    · subst j; cases h; exact .here
    · cases h
  | pi A B x y =>
    rw [address] at h
    cases r : address B (i+1) with
    | some u => rw [r] at h; cases h; exact .down (y r)
    | none =>
      rw [r] at h
      cases l : address A i with
      | none => simp [l] at h
      | some u => simp [l] at h; subst path; exact .left (x l)
  | _ => cases h

theorem address.ren (B : Tm S) (ρ : Nat → Nat) (u : Function.Injective ρ) (i : Nat) :
    address (B.ren ρ) (ρ i) = address B i := by
  induction B generalizing ρ i with
  | var => simp [Tm.ren, address, u.eq_iff]
  | pi A B x y =>
    have g : Function.Injective (under ρ) := by
      intro j k h
      cases j <;> cases k <;> first | rfl | cases h | exact congrArg Nat.succ (u (Nat.succ.inj h))
    have h : address (B.ren (under ρ)) (ρ i + 1) = _ := y _ g (i+1)
    rw [Tm.ren, address, address, x ρ u, h]
  | _ => rfl

theorem address.arrow (A B : Tm S) (i : Nat) :
    address (arr A B) i = match address B i with
    | some u => some (true::u)
    | none => (address A i).map (false :: ·) := by
  rw [arr, address,
    show address (B.ren Nat.succ) (i+1) = _ from address.ren B Nat.succ (fun _ _ => Nat.succ.inj) i]

theorem address.right (h : address B i = some path) (A : Tm S) :
    address (arr A B) i = some (true::path) := by
  rw [arrow, h]

theorem address.all (h : address B (i+1) = some path) (e : S) :
    address (pi (sort e) B) i = some (true::path) := by
  rw [address, h]

end FrontierResearch.PolyReturn
