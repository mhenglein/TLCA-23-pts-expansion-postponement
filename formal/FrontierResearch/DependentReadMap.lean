import FrontierResearch.DependentReadProject

namespace FrontierResearch.DependentRead
open Tm Regular
open NormalReturn (arr)
open HeadCall (CanType)
open FreshApplied (Fresh)
open PolyReturn (push point)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z : List (Tm S)} {e p s : S} {A B U : Tm S}
  {v a d h w x y z : Tm S} {σ τ δ : Nat → Tm S} {i j k : Nat} {path : Address}
  {μ ν : Nat → Option Address}

theorem maps (d : MapTo P .ordinary Z Γ σ) (j : MapTo P .ordinary Γ Δ δ) :
    MapTo P .ordinary Z Δ (fun i => (σ i).sub δ) := by
  refine ⟨j.valid, ?_⟩
  intro i U k
  rw [← sub_sub]
  exact transport (d.vars k) j

/-- The images need not take the same steps. Convert at their
    reduced declaration types after ordinary subject reduction. -/
theorem advanceMap (v : Valid P .only Z) (d : MapTo P .ordinary Z Γ σ)
    (h : ∀ i, Red (σ i) (τ i)) : MapTo P .ordinary Z Γ τ := by
  refine ⟨d.valid, ?_⟩
  intro i U k
  obtain ⟨_, y⟩ := FailedReturn.assigned v k
  have z := Subject.reduction (transport (Subject.sound y) d) (point U h)
  exact .conv rfl (Subject.reduction (d.vars k) (h i)) z (.red (point U h))

theorem useMap (d : MapTo P .ordinary Z Γ σ) (x : R P Z A (sort s))
    (y : D P Γ a (A.sub σ)) : MapTo P .ordinary (A :: Z) Γ (push σ a) :=
  maps (extend d (transport (Subject.sound x) d)) (Barrier.one y)

def Reads (μ : Nat → Option Address) (P : Spec S) (Γ : List (Tm S)) (σ : Nat → Tm S) :=
  ∀ {i path}, μ i = some path → CanType P Γ (σ i)

def Rebuild (P : Spec S) (e : S) (Z : List (Tm S)) (μ : Nat → Option Address)
    (B : Tm S) :=
  ∀ {Γ σ}, Fresh P e → Valid P .only Γ → MapTo P .ordinary Z Γ σ →
    Reads μ P Γ σ → R P Γ (B.sub σ) (sort e)

inductive Scheme (P : Spec S) (e : S) :
    List (Tm S) → (Nat → Option Address) → Tm S → Prop where
  | leaf {Z μ i : _} : μ i = some .leaf → Rebuild P e Z μ (var i) →
      Scheme P e Z μ (var i)
  | base {Z μ : _} : Scheme P e Z μ (sort e)
  | arrow {Z μ ν A B : _} : Rebuild P e Z μ (arr A B) →
      (∀ {i p}, ν i = some p → μ i = some (.down p)) →
      Scheme P e Z ν B → Scheme P e Z μ (arr A B)
  | bind {Z μ ν A B s : _} : R P Z A (sort s) → Rebuild P e Z μ (pi A B) →
      (∀ {p}, ν 0 = some p → Tip p 0 B) →
      (∀ {i p}, ν (i+1) = some p → μ i = some (.down p)) →
      Scheme P e (A :: Z) ν B → Scheme P e Z μ (pi A B)

theorem Scheme.typed (d : Scheme P e Z μ B) : Rebuild P e Z μ B := by
  cases d with
  | leaf _ x | arrow x _ _ | bind _ x _ _ _ => exact x
  | base => exact fun w v _ _ => v.sorts w.ax

end FrontierResearch.DependentRead
