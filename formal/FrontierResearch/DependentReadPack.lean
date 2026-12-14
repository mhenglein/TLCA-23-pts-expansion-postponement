import FrontierResearch.DependentReadInputs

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

/-- The paths collectively track each earlier argument. -/
structure Covered (P : Spec S) (e : S) (Z : List (Tm S)) (B : Tm S) : Prop where
  typed : R P Z B (sort e)
  bare : Bare B
  tracks : ∃ μ, Scheme P e Z μ B ∧
    (∀ i, i < Z.length → ∃ path, μ i = some path) ∧
    ∀ {i path}, μ i = some path → i < Z.length ∧ Tip path i B

theorem Covered.abstractOne (w : Fresh P e) (z : Inputs P Z)
    (a : R P Z A (sort s)) (b : Bare A) (h : Covered P e (A :: Z) B) :
    Covered P e Z (pi A B) := by
  have x := Has.prod a h.typed (w.rule _)
  have t := Bare.prod b h.bare
  obtain ⟨ν, v, f, g⟩ := h.tracks
  let μ := fun i => (ν (i+1)).map Address.down
  have u (i) (l : i < Z.length) : ∃ p, μ i = some p := by
    obtain ⟨p, j⟩ := f (i+1) (Nat.succ_lt_succ l)
    exact ⟨.down p, by simp [μ, j]⟩
  refine ⟨x, t, μ, .bind a (rebuild z t x u) (fun j => (g j).2) ?_ v, u, ?_⟩
  · intro i p k
    simp [μ, k]
  · intro i p k
    cases r : ν (i+1) with
    | none => simp [μ, r] at k
    | some path =>
      simp [μ, r] at k
      subst p
      exact ⟨Nat.lt_of_succ_lt_succ (g r).1, .down (g r).2⟩

theorem Covered.pack (w : Fresh P e) (z : Inputs P Z) (h : Covered P e Z B) :
    Family P e (prod Z B) := by
  induction z generalizing B with
  | nil =>
    obtain ⟨μ, v, _, t⟩ := h.tracks
    have eq : μ = empty := by
      funext i
      cases r : μ i with
      | none => rfl
      | some _ => exact False.elim (Nat.not_lt_zero i (t r).1)
    subst μ
    exact v
  | cons l a b _ j => exact j (h.abstractOne w l a b)

theorem prefixArrow (w : Fresh P e) (x : R P [] A (sort s))
    (h : Family P e B) : Family P e (arr A B) := by
  refine .arrow ?_ (fun g => by cases g) h
  intro Γ σ _ v _ _
  have u := formed w h
  rw [NormalTelescope.arrSub, closed x, closed u]
  have g := NormalTelescope.anywhere x v
  exact .prod g (.wk (NormalTelescope.anywhere u v) g) (w.rule _)

end FrontierResearch.DependentRead
