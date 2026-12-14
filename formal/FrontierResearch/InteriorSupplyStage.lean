import FrontierResearch.InteriorSupply

namespace FrontierResearch.InteriorSupply
open Tm Regular
open NormalTelescope (Rules Tel feed closed tail abs closeAbs skip finish)
open ActualIdentity (copy)
universe u
variable {S : Type u} {P : Spec S} {Δ Z : List (Tm S)} {e : S} {A E : Tm S} {f r x z : Tm S}
  {σ : Nat → Tm S} {i k : Nat}

/-- After supplying exactly the older images. The remaining
    arguments are present on the application spine. -/
def stage (Δ : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :=
  feed Δ σ ((abs Δ E).sub (skip Δ σ))

theorem start (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) :
    stage Z var E = copy Z E := by
  unfold stage copy
  rw [closed (closeAbs r z x (z.valid.sorts r.ax))]

theorem done (E : Tm S) : stage [] var E = E := sub_id E

theorem specialize (Δ : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :
    (stage Δ var E).sub σ = stage Δ σ E := by
  unfold stage
  rw [NormalTelescope.feedSub, sub_sub]
  rfl

theorem older (Δ : List (Tm S)) (σ : Nat → Tm S) (A : Tm S) :
    skip (Δ ++ [A]) σ = tail (skip Δ σ) := by
  funext i
  unfold skip NormalTelescope.tail
  simp only [List.length_append, List.length_cons, List.length_nil]
  congr 1
  omega

theorem feedOlder (Δ : List (Tm S)) (σ : Nat → Tm S) (A f : Tm S) :
    feed (Δ ++ [A]) σ f = feed Δ σ (app f (σ Δ.length)) := by
  induction Δ generalizing σ with
  | nil => rfl
  | cons _ _ i => rw [List.cons_append, feed, i]; rfl

def ann (Δ : List (Tm S)) (σ : Nat → Tm S) (A : Tm S) :=
  A.sub (tail (skip Δ σ))

def inner (Δ : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :=
  (abs Δ E).sub (lift (tail (skip Δ σ)))

theorem before (Δ : List (Tm S)) (σ : Nat → Tm S) (A E : Tm S) :
    stage (Δ ++ [A]) σ E =
      feed Δ σ (app (lam (ann Δ σ A) (inner Δ σ E)) (σ Δ.length)) := by
  rw [stage, DomainDescent.absOuter, older, feedOlder]
  rfl

theorem after (Δ : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :
    stage Δ σ E = feed Δ σ ((inner Δ σ E).inst (σ Δ.length)) := by
  unfold stage inner
  have k : σ Δ.length = skip Δ σ 0 := by simp [skip]
  rw [k, finish]

end FrontierResearch.InteriorSupply
