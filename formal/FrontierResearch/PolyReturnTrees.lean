import FrontierResearch.PolyReturnUse

namespace FrontierResearch.PolyReturn
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalReturn (arr)
open ClosedReturn (H)
universe u
variable {S : Type u} {P : Spec S} {e : S} {A B n : Tm S} {i j k l : Nat}

/-- n enclosing type parameters. Arrows are independent with respect
    to the term argument, and may depend freely on type parameters. -/
inductive Tree (e : S) : Nat → Tm S → Prop
  | base {n : Nat} : Tree e n (sort e)
  | param {i n : Nat} : i < n → Tree e n (var i)
  | all {n B : _} : Tree e (n+1) B → Tree e n (pi (sort e) B)
  | arrow {n A B : _} : Tree e n A → Tree e n B → Tree e n (arr A B)

theorem Tree.scheme (v : Tree e k B) (P : Spec S) : Scheme P e B := by
  induction v with
  | base => exact .base
  | param => exact .param
  | all _ j => exact .all j
  | arrow _ _ x y => exact .arr x y

theorem Tree.outside (v : Tree e k B) (h : k ≤ i) : address B i = none := by
  induction v generalizing i with
  | base => rfl
  | param l => simp [address, Nat.ne_of_lt (Nat.lt_of_lt_of_le l h)]
  | all _ j => rw [address, j (Nat.succ_le_succ h)]; rfl
  | arrow _ _ x y => rw [address.arrow, x h, y h]; rfl

theorem Tree.normal (v : Tree e k B) : NF B := by
  induction v with
  | base => exact .sort
  | param => exact .var
  | all _ j => exact .pi .sort j
  | arrow _ _ x y => exact .pi x (y.ren _)

theorem Tree.family (v : Tree e 0 B) (P : Spec S) : Family P e B :=
  ⟨v.scheme P, fun _ => v.outside (Nat.zero_le _)⟩

theorem Tree.idType (e : S) : Tree e 0 (H e) :=
  .all (.arrow (.param (by decide)) (.param (i := 0) (by decide)))

theorem Tree.onlyInput (e : S) : Tree e 0 (pi (sort e) (arr (var 0) (sort e))) :=
  .all (.arrow (.param (by decide)) .base)

theorem Tree.two (e : S) :
    Tree e 0 (pi (sort e) (pi (sort e) (arr (arr (var 1) (var 0)) (arr (var 1) (var 0))))) :=
  .all (.all (.arrow (.arrow (.param (by decide)) (.param (by decide)))
    (.arrow (.param (by decide)) (.param (by decide)))))

end FrontierResearch.PolyReturn
