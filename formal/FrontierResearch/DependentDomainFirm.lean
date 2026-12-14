import FrontierResearch.DependentDomain

namespace FrontierResearch.DependentDomain
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open LambdaInput (Cofinal)
open NormalTelescope (prod feed skip dummy system)
open NormalReturn (arr)
open SupplyReturn (Raised Suffix Right layer LayerMap)
open SortWitness (NoPi NoSort)
variable {F G : Tm S → Prop} {o h : Nat}

open Uniqueness (Functional view sortEq sameSort)

/-- On a firm term which already has an R sort, every ordinary
    sorting of a convertible term can be recovered in R. -/
inductive Firm (P : Spec S) : Tm S → Prop where
  | normal {T : Tm S} : NF T → Firm P T
  | inert {T : Tm S} : NoPi T → NoSort T → Firm P T
  | functional {T : Tm S} : Functional P → Firm P T
  | product {A B : Tm S} : Firm P A → Firm P B → Firm P (pi A B)

theorem underInv (q : ∀ i, ψ (ρ i) = i) : ∀ i, under ψ (under ρ i) = i := by
  intro i
  cases i <;> simp [under, q]

theorem cancelRen (q : ∀ i, ψ (ρ i) = i) (T : Tm S) : (T.ren ρ).ren ψ = T := by
  have k : (fun i => ψ (ρ i)) = id := funext q
  rw [ren_ren, k, Spines.renId]

theorem Firm.ren (h : Firm P T) (q : ∀ i, ψ (ρ i) = i) : Firm P (T.ren ρ) := by
  induction h generalizing ρ ψ with
  | normal v => exact .normal (v.ren _)
  | functional w => exact .functional w
  | product _ _ i j => exact .product (i q) (j (underInv q))
  | inert v w =>
    refine .inert ?_ ?_
    · intro A B r
      have z := r.ren ψ
      rw [cancelRen q] at z
      exact v z
    · intro s r
      have z := r.ren ψ
      rw [cancelRen q] at z
      exact w z

theorem ordinaryBack (x : R P Γ A (sort s)) (r : Red A X) (u : D P (X :: Γ) B (sort t)) :
    D P (A :: Γ) B (sort t) := by
  have d := Subject.sound x
  have v := (valid d).extend d
  have m : MapTo P .ordinary (X :: Γ) (A :: Γ) var := by
    refine ⟨v, ?_⟩
    intro i T z
    rw [sub_id]
    cases z with
    | zero => exact .conv rfl (.start d) (.wk (Subject.reduction d r) d) (.red (r.ren _))
    | succ g => exact .wk ((valid d).vars g) d
  have z := transport u m
  rwa [sub_id] at z

theorem Firm.retype (w : Firm P T) (x : R P Γ T (sort s)) (y : D P Γ U (sort t))
    (c : Conv T U) : R P Γ T (sort t) := by
  induction w generalizing Γ U s t with
  | normal v => exact v.retype x (Subject.reduction y (v.down c.symm))
  | inert p q => cases SortWitness.same p q (Subject.sound x) y c; exact x
  | functional f => cases sameSort f (Subject.sound x) y c; exact x
  | product _ _ i j =>
    obtain ⟨_, _, d, b, _⟩ := Pair.form x
    obtain ⟨_, l, r⟩ := c.join
    obtain ⟨_, _, rfl, g, h⟩ := l.pi_inv
    cases view (Subject.reduction y r) with
    | prod u v rule eq =>
      cases sortEq eq
      exact .prod (i d u (.red g)) (j b (ordinaryBack d g v) (.red h)) rule


end FrontierResearch.DependentDomain
