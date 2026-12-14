import FrontierResearch.SingleChangeBoundary

namespace FrontierResearch.SingleChange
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
open NormalTelescope (seven sevenNF sevenFixed ClosedSpecializes)
open ClosedReturn (Lost appendLast)
open DependentDomain (Fit Apart)
variable {lo n : Nat} {W G₀ K D₀ Q : Tm S}
variable {N : Nat}

theorem amongClosed (r : Rules P e) (z : Tel P Z) (d : Supply P Z [] σ)
    (x : R P Z E (sort e)) (v : NF E) (w : Ends e n E) (j : 0 < n)
    (l : N ≤ n) (h : Lost P [] (E.sub σ)) : AtBoundary P e N := by
  induction z generalizing σ E n with
  | nil =>
    rw [NormalTelescope.closed x] at h
    exact (h .refl _ x).elim
  | @cons Z A s g a t i =>
    by_cases u : SomeSort P [] ((pi A E).sub (tail σ))
    · obtain ⟨_, y, c, p⟩ := closedDrop d u h
      exact ⟨Z, [], _, _, _, _, n, .cons g a t, .base d.older, x, v, w, j, y, c, u,
        lambdaLost p y, .inr ⟨rfl, l, p⟩⟩
    exact i d.older (.prod t x (r.rule _)) (.pi a v) (.step w) (by omega)
      (by omega) (lost u)

/-- At a local declaration the unchanged variable is substituted by
    lifting the same substitution. No R conversion is used. -/
theorem locate (r : Rules P e) (z : Tel P Z) (d : Blocks P Z Γ σ)
    (x : R P Z E (sort e)) (v : NF E) (w : Ends e n E) (j : 0 < n)
    (l : Γ.length + n = N) (h : Lost P Γ (E.sub σ)) : AtBoundary P e N := by
  induction d generalizing E n with
  | base u => exact amongClosed r z u x v w j (by simp at l; omega) h
  | @more Z Γ σ A Y s f y c i =>
    cases z with
    | cons g a t =>
      by_cases u : SomeSort P Γ ((pi A E).sub σ)
      · exact ⟨_, _, _, _, _, _, _, .cons g a t, f, x, v, w, j, ⟨_, y⟩, c, u, h, .inl l⟩
      exact i g (.prod t x (r.rule _)) (.pi a v) (.step w) (by omega)
        (by simp only [List.length_cons] at l; omega) (lost u)

open NormalTelescope (check checkNF checkSorted genericSeven dummySort)
open SortArgument (five)

theorem start (r : Rules P e) (z : Tel P Z) (d : Blocks P Z Γ σ)
    (x : R P Z E (sort e)) (v : NF E) (y : R P Γ W (sort e))
    (c : Conv W (dummy e (E.sub σ)))
    (u : ¬ HeadCall.CanType P (W :: Γ) (five e)) :
    AtBoundary P e (Γ.length + 2) := by
  have a := dummySort r x
  have t := Tel.cons z (NF.pi NF.sort (v.ren _)) a
  have l : Blocks P (dummy e E :: Z) (W :: Γ) (lift σ) := by
    apply Blocks.more d y
    unfold dummy
    rw [NormalTelescope.arrSub]
    exact c
  have j := Has.wk (checkSorted r x) a
  have k := Has.prod j (genericSeven r x) (r.rule _)
  apply locate r t l k (.pi ((checkNF e v).ren _) (sevenNF _)) (.step .last)
    (by decide) rfl
  intro V g q b
  obtain ⟨_, _, rfl, _, h⟩ := g.pi_inv
  change Red (seven e) _ at h
  cases (sevenNF e).frozen h
  obtain ⟨_, z⟩ := codomain b
  obtain ⟨_, _, _, p, _⟩ := Pair.appInv z
  have m := Thin.drop (valid (Has.start y)) p (m := five e) .refl
  rw [Thin.lower] at m
  exact u ⟨_, m⟩


end FrontierResearch.SingleChange
