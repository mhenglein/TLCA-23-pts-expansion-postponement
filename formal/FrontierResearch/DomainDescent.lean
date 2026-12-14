import FrontierResearch.ResidualCallHandles

namespace FrontierResearch.DomainDescent
open Tm Regular
open NormalTelescope (feed)
open ResidualCall (Source Mark Block Hit)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z : List (Tm S)} {p s t : S} {A B X Y T U V : Tm S}
  {u a b c d f g h m n r w x y z : Tm S} {σ : Nat → Tm S} {i j k l : Nat} {H : Source S}

/-- A comparison challenge can make the original assignment into
    a request by applying its inhabitant to a finite spine. Maps and
    left reductions may intervene. -/
inductive Route (P : Spec S) : List (Tm S) → Tm S → Tm S →
    List (Tm S) → Tm S → Tm S → Prop
  | done {Γ A a : _} : Route P Γ A a Γ A a
  | cut {Γ A a X Δ T c : _} : Red A X → Route P Γ X a Δ T c → Route P Γ A a Δ T c
  | move {Γ A a Δ σ Z T c : _} : MapTo P .ordinary Γ Δ σ →
      Route P Δ (A.sub σ) (a.sub σ) Z T c → Route P Γ A a Z T c
  | feed {Γ A B a w Δ T c : _} : D P Γ w A →
      Route P Γ (B.inst w) (app a w) Δ T c → Route P Γ (pi A B) a Δ T c

theorem Route.typed (r : Route P Γ A a Δ T c) (x : D P Γ A (sort s)) (y : D P Γ a A) :
    (∃ t, D P Δ T (sort t)) ∧ D P Δ c T := by
  induction r generalizing s with
  | done => exact ⟨⟨_, x⟩, y⟩
  | cut l _ i =>
    have d := Subject.reduction x l
    exact i d (.conv rfl y d (.red l))
  | move j _ i => exact i (transport x j) (transport y j)
  | feed u _ i =>
    obtain ⟨_, k⟩ := codomain x
    exact i (instantiate k u) (.app y u)

def Miss (P : Spec S) (H : Source S) (Γ : List (Tm S)) (A a : Tm S) :=
  ∃ Δ X Y c p, Route P Γ A a Δ X c ∧ D P Δ c X ∧
    R P Δ X (sort p) ∧ ¬ R P Δ Y (sort p) ∧ Hit P H Δ X Y

theorem miss (b : Block P Γ A U) (r : Red U V) (h : Mark P H Γ A V)
    (x : D P Γ A (sort s)) (y : D P Γ a A) : Miss P H Γ A a := by
  induction b generalizing V s a with
  | move j _ i =>
    obtain ⟨_, _, _, _, _, k, g⟩ := i (r.sub _) (h.move x j) (transport x j) (transport y j)
    exact ⟨_, _, _, _, _, .move j k, g⟩
  | cut t _ i =>
    obtain ⟨_, u, z⟩ := h.project t x
    have d := Subject.reduction x t
    obtain ⟨_, _, _, _, _, k, g⟩ := i (r.trans z) u d (.conv rfl y d (.red t))
    exact ⟨_, _, _, _, _, .cut t k, g⟩
  | @test Γ T U p l _ i =>
    by_cases g : R P Γ V (sort p)
    · exact i _ r g .refl h x y
    · obtain ⟨_, _, j, f, _, d, n⟩ := h.split (Q := fun m => R P Γ m (sort p)) l g
      exact ⟨_, _, _, _, _, .cut j .done, .conv rfl y (Subject.sound d) (.red j), d, n, f⟩
  | feed u t _ i =>
    obtain ⟨_, l⟩ := domain x
    obtain ⟨_, k⟩ := codomain x
    have w := Has.conv rfl u l t
    cases h with
    | pi _ g =>
      obtain ⟨_, _, _, _, _, z, m⟩ := i _ _ r .refl (g.inst (.id _) k w)
        (instantiate k w) (.app y w)
      exact ⟨_, _, _, _, _, .feed w z, m⟩

end FrontierResearch.DomainDescent
