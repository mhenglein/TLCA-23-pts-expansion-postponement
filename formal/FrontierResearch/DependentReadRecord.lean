import FrontierResearch.DependentReadReturn

namespace FrontierResearch.DependentRead
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel Supply applyConv prod feed closed closedRen closeProd tail)
open BareResult (Bare)
open Uniqueness (Functional)
open VisibleArgument (Matches AtHead)
open NormalReturn (arr)
open HeadCall (CanType)
open ExtraArgument.Fixed (NF)
open Uniqueness (view piParts)
open FreshApplied (Fresh Chain)
open VisibleArgument (Seen)
open MarkedStop (Hide)
open PolyReturn (push pushSub pushSucc pushZero point restore)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p q s t o : S}
  {A B C L X Y T U V W I E F G M N D₀ J K O R₀ : Tm S}
  {p₀ u v a b c d f g h m n r w x y z : Tm S} {args rest : List (Tm S)}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j k l lo : Nat}
  {path : Address} {μ ν : Nat → Option Address}

def record (e : S) (Z : List (Tm S)) : Tm S :=
  pi (prod Z (sort e)) (feed Z (fun i => var (i+1)) (var 0))

theorem visibleFeed (Z : List (Tm S)) (ρ : Nat → Nat) :
    AtHead 0 (feed Z (fun i => var (ρ i)) (var 0)) ∧
    Bare (feed Z (fun i => var (ρ i)) (var 0)) ∧
    ∀ i, i < Z.length → Seen 0 (ρ i) (feed Z (fun i => var (ρ i)) (var 0)) := by
  induction Z generalizing ρ with
  | nil => exact ⟨.var, .var, fun i p => (Nat.not_lt_zero i p).elim⟩
  | cons A Z j =>
    obtain ⟨h, b, g⟩ := j (fun i => ρ (i+1))
    refine ⟨.app h, .app b .var, ?_⟩
    intro i l
    cases i with
    | zero => exact .here h
    | succ i => exact .more (g i (Nat.lt_of_succ_lt_succ l))

theorem recordTip (e : S) (l : i < Z.length) : Tip .test i (record e Z) :=
  .test ((visibleFeed Z Nat.succ).2.2 i l)

theorem bareProd (z : Inputs P Z) (v : Bare T) : Bare (prod Z T) := by
  induction z generalizing T with
  | nil => exact v
  | cons _ _ n _ j => exact j (.prod n v)

theorem bareRecord (z : Inputs P Z) (e : S) : Bare (record e Z) :=
  .prod (bareProd z .sort) (visibleFeed Z Nat.succ).2.1

theorem recordSort (w : Fresh P e) (z : Inputs P Z) : R P Z (record e Z) (sort e) := by
  have v := z.tel.valid
  have c := closeProd w.base z.tel (v.sorts w.ax)
  have a := NormalTelescope.anywhere c v
  have d : Supply P Z Z var :=
    ⟨v, fun _ _ => .var, fun l => ⟨_, v.vars l, by rw [sub_id]; exact .red .refl⟩⟩
  have u := Has.start a
  rw [closedRen c] at u
  exact .prod a ((d.up a).use c u) (w.rule _)

theorem indexed (w : Fresh P e) (z : Inputs P Z) (l : Lookup Z j (sort e)) :
    Family P e (prod Z (arr (record e Z) (var j))) :=
  (returnParam w z (recordSort w z) (bareRecord z e) l
    (fun _ p _ => ⟨_, recordTip e p⟩)).pack w z

theorem constant (w : Fresh P e) (z : Inputs P Z) :
    Family P e (prod Z (arr (record e Z) (sort e))) :=
  (returnSort w z (recordSort w z) (bareRecord z e)
    (fun _ p => ⟨_, recordTip e p⟩)).pack w z

end FrontierResearch.DependentRead
