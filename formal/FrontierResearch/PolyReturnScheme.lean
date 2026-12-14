import FrontierResearch.PolyReturnAddress

namespace FrontierResearch.PolyReturn
open Tm Regular
open NormalReturn (arr)
open FreshApplied (Fresh)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p s t : S}
  {A B T U f g b c a d m : Tm S} {σ : Nat → Tm S} {i j : Nat} {path : List Bool}

/-- Only the parameters accessible on product paths are required. -/
def SortedAt (P : Spec S) (e : S) (Γ : List (Tm S)) (B : Tm S) (σ : Nat → Tm S) :=
  ∀ {i path}, address B i = some path → R P Γ (σ i) (sort e)

inductive Scheme (P : Spec S) (e : S) : Tm S → Prop
  | param {i : Nat} : Scheme P e (var i)
  | base : Scheme P e (sort e)
  | all {B : _} : Scheme P e B → Scheme P e (pi (sort e) B)
  | arrow {A B : _} : Scheme P e B →
      (∀ {Γ σ}, Fresh P e → Valid P .only Γ → SortedAt P e Γ (arr A B) σ →
        ∃ p, R P Γ (A.sub σ) (sort p)) →
      Scheme P e (arr A B)

theorem Scheme.typed (v : Scheme P e B) (w : Fresh P e) (y : Valid P .only Γ)
    (d : SortedAt P e Γ B σ) : R P Γ (B.sub σ) (sort e) := by
  induction v generalizing Γ σ with
  | param => exact d (path := []) (by simp [address])
  | base => exact y.sorts w.ax
  | all _ j =>
    have s := y.sorts w.ax
    refine .prod s (j (y.extend s) ?_) (w.rule _)
    intro i path g
    cases i with
    | zero => exact .start s
    | succ i => exact .wk (d (address.all g _)) s
  | arrow _ f j =>
    obtain ⟨_, a⟩ := f w y d
    rw [NormalTelescope.arrSub]
    exact .prod a (.wk (j y fun g => d (address.right g _)) a) (w.rule _)

theorem Scheme.arr (x : Scheme P e A) (y : Scheme P e B) :
    Scheme P e (arr A B) := by
  refine .arrow y ?_
  intro Γ σ w v d
  refine ⟨e, x.typed w v ?_⟩
  intro i path g
  cases t : address B i with
  | some u => exact d (address.right t _)
  | none => exact d (i := i) (path := false::path) (by rw [address.arrow, t, g]; rfl)

theorem restore (w : Fresh P e) (c : Conv T U) (x : R P Γ T (sort p))
    (y : R P Γ U (sort e)) : R P Γ U (sort p) := by
  have g := w.isolated _ (SortPaths.joint (Subject.sound x) (Subject.sound y) c)
  rwa [g]

theorem read (w : Fresh P e) (v : Follows path m) (a : D P Γ b (sort e))
    (y : R P Γ (m.inst b) T) : R P Γ b (sort e) := by
  obtain ⟨_, j⟩ := v.read y
  exact .reduce rfl j (FreshApplied.rigid w a (Subject.sound j))

end FrontierResearch.PolyReturn
