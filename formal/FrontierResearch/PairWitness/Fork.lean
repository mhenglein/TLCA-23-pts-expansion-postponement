import FrontierResearch.PairWitness.Terminal

namespace FrontierResearch.PairWitness
open Tm Regular
open Erasing (One)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {A b a I J X : Tm S} {e q r : S}

/-- Πw:e.I with w unused. -/
def box (e : S) (I : Tm S) := pi (sort e) (up I)

/-- A root contraction exposes the box, with a possibly strict mismatch at A. -/
def hide (e : S) (A b a : Tm S) := app (lam A (box e b)) a

theorem openBox (e : S) (b a : Tm S) : (box e b).inst a = box e (b.inst a) := by
  change pi (sort e) ((up b).sub (lift (single a))) = pi (sort e) (up (b.inst a))
  rw [up, sub_ren_succ]
  rfl

theorem root (e : S) (A b a : Tm S) : WeakHead.Step (hide e A b a) (box e (b.inst a)) := by
  rw [← openBox]
  exact .root

theorem boxRed (e : S) (d : Red I J) : Red (box e I) (box e J) :=
  .pi .refl (d.ren Nat.succ)

theorem join (e : S) (A : Tm S) (d : Red I (b.inst a)) :
    Conv (box e I) (hide e A b a) :=
  (Conv.red (boxRed e d)).trans (.symm (.red (root e A b a).red))

/-- The only applications considered have one step in each declaration.
    V = Πw:e.I, U = (λz:A.Πw:e.b) a, I → b[a/z]. -/
def Test (P : Spec S) (e q r : S) :=
  ∀ {Γ A b a I}, R P Γ (box e I) (sort q) → R P Γ (hide e A b a) (sort e) →
    One I (b.inst a) →
    Answer P (outer e r Γ (box e I)) (W e r (box e I)) (up (hide e A b a))

variable (g : Gate P e q r)
include g

theorem necessary (ep : EP P) : Test P e q r := by
  intro Γ A b a I v u d
  exact Pair.necessary ep (declaration g v) (.wk u (forms g v))
    (input g v u (join e A d.red))

theorem notApp {f x : Tm S} (d : D P Γ (app f x) (sort q)) : False := by
  obtain ⟨_, _, _, t, _⟩ := SortPaths.active d
  exact g.terminal t

/-- Even reducing in the annotation or argument before the root step
    cannot leave an application at the terminal sort. -/
theorem forceBody (h : Red (hide e A b a) X) (d : R P Γ X (sort q)) :
    ∃ Y, Red (b.inst a) Y ∧ R P Γ Y (sort e) := by
  rcases WeakHead.project (root e A b a) h with l | ⟨_, k, _⟩
  · obtain ⟨_, _, rfl, _, t⟩ := l.pi_inv
    obtain ⟨_, _, p, w, rule⟩ := Pair.form d
    cases g.cod rule
    have y := t.ren Nat.pred
    unfold up at y t
    rw [Thin.lower] at y
    exact ⟨_, y, Thin.drop (valid p) w t⟩
  · cases k <;> exact (notApp g (Subject.sound d)).elim

/-- A symbolic certificate for *all* assignments. Failure on the right
    has to rule out arbitrary further contractions, including under binders. -/
theorem fork (v : R P Γ (box e I) (sort q)) (u : R P Γ (hide e A b a) (sort e))
    (d : Red I (b.inst a)) :
    Answer P (outer e r Γ (box e I)) (W e r (box e I)) (up (hide e A b a)) ↔
      ∃ Y, Red (b.inst a) Y ∧ R P Γ Y (sort e) := by
  rw [exactTest g v u (join e A d)]
  constructor
  · rintro ⟨_, l, t⟩
    exact forceBody g l t
  · rintro ⟨_, l, t⟩
    have s := (valid u).sorts g.base
    exact ⟨_, (root e A b a).red.trans (boxRed e l), .prod s (.wk t s) g.other⟩

/-- A candidate is already positive if a reduct of the supplied argument
    has the actual declared type. The redex need not be normalizing. -/
theorem matched {v : Tm S} (old : R P Γ (box e I) (sort q))
    (u : R P Γ (hide e A b a) (sort e)) (d : Red I (b.inst a))
    (h : R P (A :: Γ) b (sort e)) (l : Red a v) (y : R P Γ v A) :
    Answer P (outer e r Γ (box e I)) (W e r (box e I)) (up (hide e A b a)) :=
  (fork g old u d).mpr ⟨_, Root.arg b l, instantiate h y⟩

end FrontierResearch.PairWitness
