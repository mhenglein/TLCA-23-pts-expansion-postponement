import FrontierResearch.PolyReturnScheme

namespace FrontierResearch.PolyReturn
open Tm Regular
open FreshApplied (Fresh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p : S} {B T U G f g b a d m : Tm S}
  {σ τ δ : Nat → Tm S} {i j k l : Nat} {path : List Bool}

def Witness (P : Spec S) (e : S) (Γ : List (Tm S)) (T a : Tm S) (path : List Bool) :=
  D P Γ a (sort e) ∧ ∃ G, Follows path G ∧ T = G.inst a

def Watches (P : Spec S) (e : S) (Γ : List (Tm S)) (T B : Tm S) (σ : Nat → Tm S) :=
  ∀ {i path}, address B i = some path → Witness P e Γ T (σ i) path

theorem Watches.readAll (v : Watches P e Γ T B σ) (w : Fresh P e)
    (x : R P Γ T (sort p)) : SortedAt P e Γ B σ := by
  intro i path g
  obtain ⟨y, _, f, rfl⟩ := v g
  exact read w f y x

theorem Watches.move (v : Watches P e Γ T B σ) (d : MapTo P .ordinary Γ Δ δ) :
    Watches P e Δ (T.sub δ) B (fun i => (σ i).sub δ) := by
  intro i path g
  obtain ⟨y, _, f, rfl⟩ := v g
  exact ⟨transport y d, _, f.map δ, sub_inst _ _ _⟩

theorem Witness.red (v : Witness P e Γ T a path) (r : Red T U) :
    ∃ b, Red a b ∧ Witness P e Γ U b path := by
  obtain ⟨y, _, f, rfl⟩ := v
  obtain ⟨_, _, l, j, eq⟩ := project f r
  exact ⟨_, l, Subject.reduction y l, _, j, eq⟩

/-- One choice per parameter suffices. Different parameters need not
    have witnesses given by a simultaneous decomposition of U. -/
theorem Watches.red (v : Watches P e Γ T B σ) (r : Red T U) :
    ∃ τ, (∀ i, Red (σ i) (τ i)) ∧ Watches P e Γ U B τ := by
  have pick (i : Nat) : ∃ b, Red (σ i) b ∧
      ∀ {path}, address B i = some path → Witness P e Γ U b path := by
    cases g : address B i with
    | none => exact ⟨_, .refl, fun k => by cases k⟩
    | some path =>
      obtain ⟨_, x, y⟩ := (v g).red r
      exact ⟨_, x, fun k => by cases k; exact y⟩
  exact ⟨fun i => Classical.choose (pick i), fun i => (Classical.choose_spec (pick i)).1,
    fun {i path} g => (Classical.choose_spec (pick i)).2 g⟩

theorem point (m : Tm S) (h : ∀ i, Red (σ i) (τ i)) :
    Red (m.sub σ) (m.sub τ) := by
  have up {σ τ : Nat → Tm S} (h : ∀ i, Red (σ i) (τ i)) :
      ∀ i, Red (lift σ i) (lift τ i) := by
    rintro (_|i)
    · exact .refl
    exact (h i).ren _
  induction m generalizing σ τ with
  | var => exact h _
  | sort => exact .refl
  | app _ _ i j => exact .app (i h) (j h)
  | pi _ _ i j => exact .pi (i h) (j (up h))
  | lam _ _ i j => exact .lam (i h) (j (up h))

end FrontierResearch.PolyReturn
