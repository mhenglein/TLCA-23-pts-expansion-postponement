import FrontierResearch.DependentReadPack

namespace FrontierResearch.DependentRead
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel applyConv prod feed closed closedRen closeProd tail)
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

/-- The result can end in a parameter with a completely unknown
    product structure. All other slots may use distinct paths in A. -/
theorem returnParam (w : Fresh P e) (z : Inputs P Z)
    (x : R P Z A (sort s)) (b : Bare A) (k : Lookup Z j (sort e))
    (h : ∀ i, i < Z.length → i ≠ j → ∃ path, Tip path i A) :
    Covered P e Z (arr A (var j)) := by
  let ν : Nat → Option Address := fun i => if i = j then some .leaf else none
  have y := z.tel.valid.vars k
  have l := (z.lookup k).1
  have v : Scheme P e Z ν (var j) := by
    refine .leaf (by simp [ν]) ?_
    intro Γ σ f _ d r
    obtain ⟨_, u⟩ := r (i := j) (path := .leaf) (by simp [ν])
    exact .reduce rfl u (FreshApplied.rigid f (d.vars k) (Subject.sound u))
  have ax := Has.prod x (Has.wk y x) (w.rule _)
  have t : Bare (arr A (var j)) := .prod b .var
  let μ : Nat → Option Address := fun i =>
    if i = j then some (.down .leaf)
    else if d : i < Z.length ∧ i ≠ j then some (.left (h i d.1 d.2).choose) else none
  have full (i) (p : i < Z.length) : ∃ a, μ i = some a := by
    by_cases e : i = j
    · exact ⟨.down .leaf, by simp [μ, e]⟩
    · exact ⟨.left (h i p e).choose, by simp [μ, e, p]⟩
  refine ⟨ax, t, μ, .arrow (rebuild z t ax full) ?_ v, full, ?_⟩
  · intro i g r
    by_cases p : i = j
    · subst i; simp [ν] at r; subst g; simp [μ]
    · simp [ν, p] at r
  · intro i g r
    by_cases p : i = j
    · subst i; simp [μ] at r; subst g; exact ⟨l, .down .here⟩
    · by_cases a : i < Z.length
      · simp [μ, p, a] at r
        subst g
        exact ⟨a, .left (h i a p).choose_spec⟩
      · simp [μ, p, a] at r

theorem returnSort (w : Fresh P e) (z : Inputs P Z)
    (x : R P Z A (sort s)) (b : Bare A)
    (h : ∀ i, i < Z.length → ∃ path, Tip path i A) :
    Covered P e Z (arr A (sort e)) := by
  have ax := Has.prod x (Has.wk (z.tel.valid.sorts w.ax) x) (w.rule _)
  have t : Bare (arr A (sort e)) := .prod b .sort
  let μ : Nat → Option Address := fun i =>
    if d : i < Z.length then some (.left (h i d).choose) else none
  have full (i) (p : i < Z.length) : ∃ a, μ i = some a :=
    ⟨.left (h i p).choose, by simp [μ, p]⟩
  refine ⟨ax, t, μ, .arrow (ν := empty) (rebuild z t ax full) (fun g => by cases g) .base,
    full, ?_⟩
  intro i g r
  by_cases a : i < Z.length
  · simp [μ, a] at r
    subst g
    exact ⟨a, .left (h i a).choose_spec⟩
  · simp [μ, a] at r

end FrontierResearch.DependentRead
