import FrontierResearch.DependentDomainSpine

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

open ClosedReturn (Data Shape test run runInst revealMore)
open NormalTelescope (abs)

/-- Round six of the fixed test is exactly round two of the
    ordinary application spine. -/
theorem sixEq (r : Rules P e) (d : Data P e L (run Z σ) a) :
    Delay.advance 6 (test e L (lam L (run Z σ)) a) = dev (dev (feed Z σ a)) := by
  rw [show 6 = 3 + 3 by rfl, revealMore r d, Delay.advance, d.first, runInst]
  rfl

theorem six (r : Rules P e) (v : Supply P Z [] σ) (d : Data P e L (run Z σ) a)
    (h : Second P Z σ a) : R P [] (Delay.advance 6 (test e L (lam L (run Z σ)) a)) (sort e) := by
  rw [sixEq r d]
  have t := d.twice.1
  rw [runInst] at t
  exact (twice d.right v h t).normal .sort

theorem oldestPair (z : Tel P Z) (v : Supply P Z [] σ)
    (l : 2 ≤ Z.length) (k : abs Z E = lam A (lam B b)) :
    ∃ τ, Tel P [B, A] ∧ Supply P [B, A] [] τ ∧
      τ 0 = σ (Z.length - 2) ∧ τ 1 = σ (Z.length - 1) := by
  induction z generalizing σ E with
  | nil => simp at l
  | @cons Z X _ t n x j =>
    by_cases p : 2 ≤ Z.length
    · obtain ⟨τ, h, d, u, w⟩ := j v.older p (E := lam X E) k
      unfold NormalTelescope.tail at u w
      simp only [List.length_cons]
      exact ⟨τ, h, d, by rw [u]; congr 1; omega, by rw [w]; congr 1; omega⟩
    · cases Z with
      | nil => simp at l
      | cons Y Z =>
        cases Z with
        | nil =>
          change lam Y (lam X E) = lam A (lam B b) at k
          cases k
          exact ⟨σ, .cons t n x, v, rfl, rfl⟩
        | cons => simp at p

theorem twoSorts (z : Tel P [B, A]) (v : Supply P [B, A] [] σ)
    (h : ¬ Fit P [] (σ 0) (dev (B.inst (σ 1)))) :
    (∃ s, R P [] (dev (B.inst (σ 1))) (sort s)) ∧
    ∃ D b C p, σ 0 = lam D b ∧ NF D ∧ R P [D] b C ∧
      R P [] (pi D C) (sort p) ∧ Conv (pi D C) (dev (B.inst (σ 1))) := by
  have u : B.sub (tail σ) = B.inst (σ 1) := by
    cases z with
    | cons _ _ x =>
      apply NormalTelescope.scope x
      intro i l
      cases i with
      | zero => rfl
      | succ => simp at l
  have k : Covered P [A] [] (tail σ) := by
    cases z with
    | cons t _ _ =>
      intro i T l
      cases l with
      | zero =>
        cases t with
        | cons _ n x =>
          have g := v.older.get .zero
          obtain ⟨_, y, c⟩ := g
          rw [NormalTelescope.closedRen x, NormalTelescope.closed x] at c ⊢
          rw [fixed n]
          exact exactFit (.reduce rfl y (n.down c))
      | succ g => cases g
  constructor
  · cases z with
    | cons t n x =>
      rw [← u]
      exact ⟨_, keptSort t v.older k x n⟩
  have c : Red (B.sub (tail σ)) (dev (B.inst (σ 1))) := by
    rw [u]
    exact (Par.id _).triangle.red
  have g := source (Blocks.base v) (Lookup.zero (Ξ := [A]) (A := B))
  rw [sub_ren] at g
  rcases g with ⟨_, y, t⟩ | ⟨_, _, _, x, t, (⟨_, e⟩ | ⟨_, _, _, w, rfl, n, a⟩)⟩
  · exact (h (literalFit y (t.trans (.red c)))).elim
  · cases e
  · exact ⟨_, _, _, _, w, n, a, x, t.trans (.red c)⟩

/-- This necessary condition is on *the very input being tested*.
    The remaining actuals, including any beyond the second, need
    only have the original C089 typings. -/
def MissSecond (P : Spec S) (Z : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :=
  2 ≤ Z.length ∧ ∃ A B b D m C s p,
    abs Z E = lam A (lam B b) ∧
    (∃ X y, σ (Z.length - 1) = lam X y) ∧ Demand.Uses 0 B ∧
    σ (Z.length - 2) = lam D m ∧ NF D ∧ R P [D] m C ∧ R P [] (pi D C) (sort p) ∧
    let T := dev (B.inst (σ (Z.length - 1)))
    R P [] T (sort s) ∧ Conv (pi D C) T ∧ (¬ NF T) ∧
      (¬ Fit P [] (σ (Z.length - 2)) T) ∧ Apart P [] (σ (Z.length - 2)) T ∧
      (Barrier T ∨ Shortage P [] T)

theorem sixMiss (r : Rules P e) (z : Tel P Z) (v : Supply P Z [] σ)
    (d : Data P e L (run Z σ) (abs Z E))
    (n : ¬ R P [] (Delay.advance 6 (test e L (lam L (run Z σ)) (abs Z E))) (sort e)) :
    MissSecond P Z σ E := by
  apply Classical.byContradiction
  intro u
  apply n
  apply six r v d
  apply secondAbs d.right v
  intro l A B b k
  apply Classical.byContradiction
  intro h
  obtain ⟨τ, t, y, r0, r1⟩ := oldestPair z v l k
  rw [← r0, ← r1] at h
  obtain ⟨⟨s, a⟩, D, m, C, p, eq, nd, bm, pr, c⟩ := twoSorts t y h
  have x : R P [] (τ 0) (pi D C) := by rw [eq]; exact .abs bm pr
  have bad : ¬ NF (dev (B.inst (τ 1))) :=
    fun g => h (exactFit (.reduce rfl x (g.down c)))
  have nn : ¬ NF (B.inst (τ 1)) := fun g => bad (by rw [fixed g]; exact g)
  apply u
  refine ⟨l, A, B, b, D, m, C, s, p, k, ?_, ?_, ?_, nd, bm, pr, ?_⟩
  · rw [← r1]
    cases t with
    | cons _ w _ =>
      apply Classical.byContradiction
      intro no
      apply nn
      apply w.sub
      intro i
      cases i with
      | zero => exact ⟨y.nf 1 (by simp), fun e => no ⟨_, _, e⟩⟩
      | succ => exact ⟨.var, fun e => by cases e⟩
  · cases t with
    | cons _ w _ =>
      exact Classical.byContradiction fun g => nn (SupplyReturn.noCall w g (y.nf 1 (by simp)))
  · exact r0.symm.trans eq
  · rw [← r0, ← r1]
    exact ⟨a, c, bad, h, apart h, fault x c h⟩

end FrontierResearch.DependentDomain
