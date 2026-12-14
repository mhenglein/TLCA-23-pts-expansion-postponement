import FrontierResearch.DependentDomainRange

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

def Result (P : Spec S) (F : Tm S → Prop) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ U, Patch F T U ∧ R P Γ m U

theorem Result.sorted (x : Result P F Γ m (sort s)) : R P Γ m (sort s) := by
  obtain ⟨_, u, y⟩ := x
  exact .reduce rfl y (NF.sort.down u.conv.symm)

theorem ordinaryReduce (g : D P Γ m T) (r : Red T U) : D P Γ m U := by
  rcases regular g with ⟨_, rfl⟩ | ⟨_, x⟩
  · cases r.fromSort; exact g
  · exact .conv rfl g (Subject.reduction x r) (.red r)

theorem reduceSort (x : D P Γ m T) (y : D P Γ m (sort s)) : ∃ t, Red T (sort t) := by
  have c := Uniqueness.unique Reflection.oneSort.1 (Collapse.typing x) (Collapse.typing y)
  obtain ⟨_, l, r⟩ := c.join
  rw [Red.fromSort (s := ()) r] at l
  obtain ⟨U, k, e⟩ := Collapse.pull l (m := T) rfl
  cases U with
  | sort => exact ⟨_, k⟩
  | _ => cases e

theorem readLiteral (v : Valid P .only Γ) (x : D P Γ m T) (r : Red m (sort s)) :
    Result P F Γ (sort s) T := by
  cases Uniqueness.view (Subject.reduction x r) with
  | ax a c => exact ⟨_, .literal (NF.sort.down c.symm), v.sorts a⟩

theorem readStop (w : RangeOk P Γ F) (x : D P Γ m T)
    (z : F U) (c : Conv m U) : Result P F Γ U T := by
  obtain ⟨_, l, r⟩ := c.join
  have g := Subject.reduction x l
  cases w z with
  | typ h _ y =>
    obtain ⟨_, p⟩ := reduceSort g (Subject.reduction (Subject.sound y) r)
    exact ⟨_, .literal p, h.retype y (ordinaryReduce x p) c.symm⟩
  | obj f _ _ t y =>
    have u := Determined.unique t (Subject.reduction (Subject.sound y) r) g
    exact ⟨_, .stop f u.symm, y⟩


end FrontierResearch.DependentDomain
