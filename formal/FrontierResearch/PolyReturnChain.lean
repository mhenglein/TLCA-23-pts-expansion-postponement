import FrontierResearch.PolyReturnTrees

namespace FrontierResearch.PolyReturn
open Tm Regular
open NormalTelescope (closedRen)
open NormalReturn (arr)
open FreshApplied (Fresh)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p t : S} {A B X T g a d z : Tm S}
  {σ : Nat → Tm S} {ρ ψ : Nat → Nat} {i j l : Nat} {path : List Bool}

/-- With a single type variable and final return X, the domains
    need only be R-sorted. No normality or independent use of X. -/
inductive Chain (P : Spec S) (e : S) : Tm S → Prop
  | done : Chain P e (var 0)
  | more {A B p : _} : R P [sort e] A (sort p) → Chain P e B → Chain P e (arr A B)

theorem Chain.live (v : Chain P e B) : ∃ path, address B 0 = some path := by
  induction v with
  | done => exact ⟨[], rfl⟩
  | more _ _ j =>
    obtain ⟨_, t⟩ := j
    exact ⟨_, address.right t _⟩

theorem Chain.scheme (v : Chain P e B) : Scheme P e B := by
  induction v with
  | done => exact .param
  | more x z j =>
    apply Scheme.arrow j
    intro Γ σ _ y d
    obtain ⟨_, t⟩ := z.live
    have g := d (address.right t _)
    have h : MapTo P .only [sort e] Γ σ := by
      refine ⟨y, ?_⟩
      intro i A l
      cases l with
      | zero => exact g
      | succ w => cases w
    exact ⟨_, transport x h⟩

theorem Scheme.family (v : Scheme P e B) (x : R P [] B T) : Family P e B := by
  refine ⟨v, ?_⟩
  intro i
  cases g : address B i with
  | none => rfl
  | some path =>
    have u := (address.tip g).diff (ρ := id) (ψ := Nat.succ) (Nat.ne_of_lt (Nat.lt_succ_self _))
    exact (u ((closedRen x _).trans (closedRen x _).symm)).elim

theorem Chain.family (v : Chain P e B) (w : Fresh P e) :
    Family P e (pi (sort e) B) := by
  have x : R P [sort e] B (sort e) := by
    induction v with
    | done => exact .start (.ax w.ax)
    | more y _ j => exact .prod y (.wk j y) (w.rule _)
  exact (Scheme.all v.scheme).family (.prod (.ax w.ax) x (w.rule _))

end FrontierResearch.PolyReturn
