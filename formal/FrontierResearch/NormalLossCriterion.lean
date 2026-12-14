import FrontierResearch.NormalLossThree

namespace FrontierResearch.NormalLoss
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules)
open TwoActual (Input Seed top sample Six)
open ClosedReturn (Lost)
open Delay (advance)
open LambdaInput (Cofinal)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e p s : S} {V E g b c d m n : Tm S}
  {σ : Nat → Tm S} {j k l lo : Nat}

theorem endpoint (v : Input P e Z E σ) (lo : Nat) :
    R P [] (advance 6 (sample e lo Z E σ)) (sort e) ↔
    R P [] (advance (3+Z.length) (test e Z E σ)) (sort e) := by
  rw [finish v]
  exact PrincipalSupply.pointwiseSort v lo

theorem cofinal (v : Input P e Z E σ) (lo : Nat) :
    R P [] (advance 6 (sample e lo Z E σ)) (sort e) ↔
    Cofinal P [] (test e Z E σ) := by
  rw [endpoint v lo]
  have b : Red (test e Z E σ) (advance (3+Z.length) (test e Z E σ)) :=
    Budget.later (Nat.zero_le _) _
  constructor
  · rw [finish v] at b ⊢
    intro x
    apply LambdaInput.Cofinal.back _ b
    intro V j
    cases (PrincipalSupply.questionNF v).frozen j
    exact ⟨_, _, .refl, x⟩
  · intro c
    exact Classical.byContradiction fun k =>
      TwoActual.noSort.mp ((permanent v _).mpr k) (c b)

theorem every (v : Input P e Z E σ) (lo : Nat) :
    R P [] (advance 6 (sample e lo Z E σ)) (sort e) ↔
      ∀ k, R P [] (advance k (test e Z E σ)) (sort e) := by
  refine ⟨fun d k => Classical.byContradiction fun h => ?_, fun g => (endpoint v lo).mpr (g _)⟩
  exact TwoActual.noSort.mp ((permanent v _).mpr h)
    ((cofinal v lo).mp d (Budget.later (Nat.zero_le _) _))

theorem impossible (v : Seed P e m) (k : Nat) (n : NF (advance k (top e m)))
    (d : Lost P [] (advance k (top e m))) (lo : Nat) : ¬ Six P e lo := by
  intro s
  have l : Red (top e m) (advance k (top e m)) := Budget.later (Nat.zero_le k) _
  have y := PrincipalSupply.closedCofinal v.rules ((TwoActual.sixth v.rules lo).mpr s)
    (Subject.sound (v.start 0 (Nat.le_refl _))) ⟨_, l, n⟩
  exact TwoActual.noSort.mp d (y l)

theorem fourTest (r : Rules P e) (lo : Nat) :
    (¬ Six P e lo) ↔ ∃ m, Seed P e m ∧ Edge P e 3 m := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, v, p, l⟩ := boundary r h
    exact edgeFour v p l
  · rintro ⟨_, v, _, n, d⟩
    exact impossible v _ n d lo

theorem threeTest (r : Rules P e) (lo : Nat) :
    (¬ Six P e lo) ↔ ∃ m, Seed P e m ∧ Edge P e 2 m := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, v, p, l⟩ := boundary r h
    obtain ⟨_, u, w, d⟩ := recast v p l
    exact edgeThree u w d
  · rintro ⟨_, v, _, n, d⟩
    exact impossible v _ n d lo

end FrontierResearch.NormalLoss
