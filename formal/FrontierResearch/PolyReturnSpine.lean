import FrontierResearch.PolyReturnSupply

namespace FrontierResearch.PolyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open NormalTelescope (Supply feed)
open FreshApplied (Fresh)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e q s t o : S}
  {A B C L T U f g b c a d z : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

open NormalTelescope (tail)
open DependentDomain (fixed firstCall)
open DependentTransport (Matchable)

theorem laterCall (s : Fresh P e) (v : NF a) (w : NonLam f) (x : R P [] (app f a) T)
    (u : ∀ {U}, R P [] f U → Matchable P [] (dev (dev f)) U)
    (q : ∀ {A b}, dev f = lam A b → Accept P e [] a (dev A)) :
    Matchable P [] (dev (dev (app f a))) T := by
  obtain ⟨L, C, g, y, r⟩ := Pair.appInv x
  have h := u g
  rw [NormalReturn.devApp w, fixed v]
  by_cases d : ∃ A b, dev f = lam A b
  · obtain ⟨A, b, k⟩ := d
    have j := q k
    rw [k] at h ⊢
    obtain ⟨_, t, c⟩ := h
    change R P [] (lam (dev A) (dev b)) _ at t
    obtain ⟨_, _, e, z, _⟩ := Repair.generation t
    have l := (Uniqueness.piParts ((Conv.red e).trans c)).2
    obtain ⟨_, o, i⟩ := j.replace s .refl z
    change Matchable P [] ((dev b).inst (dev a)) _
    rw [fixed v]
    exact ⟨_, i, (Conv.red o).symm.trans ((convSub l (Tm.single a)).trans (.red r))⟩
  · have t : NonLam (dev f) := fun e => d ⟨_, _, e⟩
    rw [NormalReturn.devApp t, fixed v]
    exact (h.call (.exact y)).project r

def Second (P : Spec S) (e : S) (Z : List (Tm S)) (σ : Nat → Tm S) (f : Tm S) :=
  2 ≤ Z.length → ∀ {A b}, dev (app f (σ (Z.length - 1))) = lam A b →
    Accept P e [] (σ (Z.length - 2)) (dev A)

theorem Second.older (u : Second P e (A :: Z) σ f) : Second P e Z (tail σ) f := by
  intro l B b k
  have d := u (by simp; omega) (A := B) (b := b)
  simp only [List.length_cons] at d
  unfold NormalTelescope.tail at *
  rw [show Z.length - 1 + 1 = Z.length + 1 - 1 by omega] at k
  rw [show Z.length - 2 + 1 = Z.length + 1 - 2 by omega]
  exact d k

theorem twice (s : Fresh P e) (v : NF f) (d : Supply P Z [] σ) (h : Second P e Z σ f)
    (x : R P [] (feed Z σ f) T) : Matchable P [] (dev (dev (feed Z σ f))) T := by
  induction Z generalizing σ T with
  | nil =>
    rw [feed, fixed v, fixed v]
    exact .exact x
  | cons A Z i =>
    cases Z with
    | nil => exact firstCall v (d.nf 0 (Nat.zero_lt_succ _)) x
    | cons B Z =>
      rw [feed] at x ⊢
      refine laterCall s (d.nf 0 (Nat.zero_lt_succ _)) (by intro _ _ e; cases e) x
        (fun y => i d.older (Second.older h) y) ?_
      intro D b e
      cases Z with
      | nil => exact h (Nat.le_refl 2) e
      | cons => cases e

end FrontierResearch.PolyReturn
