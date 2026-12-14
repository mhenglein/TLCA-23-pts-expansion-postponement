import FrontierResearch.ResidualCallFailure

namespace FrontierResearch.ResidualCall
open Tm Regular
open NormalTelescope (feed)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z : List (Tm S)} {s t : S}
  {A B C L X Y T U V W : Tm S} {u a b c d g h n r w x y z : Tm S} {σ : Nat → Tm S}
  {i j k l : Nat}

/-- Follow the same ordinary substitutions and the same arguments.
    The two sides can reduce independently. -/
inductive Path (P : Spec S) : List (Tm S) → Tm S → Tm S → List (Tm S) → Tm S → Tm S → Prop
  | done {Γ T U : _} : Path P Γ T U Γ T U
  | move {Γ Δ Z T U σ X Y : _} : MapTo P .ordinary Γ Δ σ →
      Path P Δ (T.sub σ) (U.sub σ) Z X Y → Path P Γ T U Z X Y
  | cut {Γ Z T U V W X Y : _} : Red T V → Red U W →
      Path P Γ V W Z X Y → Path P Γ T U Z X Y
  | feed {Γ Z A B L C V a X Y : _} : D P Γ a V → Conv V A → Conv V L →
      Path P Γ (B.inst a) (C.inst a) Z X Y → Path P Γ (pi A B) (pi L C) Z X Y

def Defeat (P : Spec S) (Γ : List (Tm S)) (T U : Tm S) :=
  ∃ Z X Y s, Path P Γ T U Z X Y ∧ R P Z X (sort s) ∧ Red X Y ∧
    ∀ W, Red Y W → ¬ R P Z W (sort s)

theorem Block.defeat (b : Block P Γ T U) (c : Conv T U) : Defeat P Γ T U := by
  induction b with
  | move j _ i =>
    obtain ⟨_, _, _, _, k, t⟩ := i (convSub c _)
    exact ⟨_, _, _, _, .move j k, t⟩
  | cut r _ i =>
    obtain ⟨_, _, _, _, k, t⟩ := i ((Conv.red r).symm.trans c)
    exact ⟨_, _, _, _, .cut r .refl k, t⟩
  | @test Γ T U s x _ i =>
    by_cases h : ∃ W, Red U W ∧ R P Γ W (sort s)
    · obtain ⟨_, g, y⟩ := h
      obtain ⟨_, _, _, _, k, t⟩ := i _ g y (c.trans (.red g))
      exact ⟨_, _, _, _, .cut .refl g k, t⟩
    · obtain ⟨_, l, r⟩ := c.join
      exact ⟨_, _, _, _, .cut .refl r .done, x, l, fun _ z w => h ⟨_, r.trans z, w⟩⟩
  | feed x d _ i =>
    obtain ⟨_, l, r⟩ := c.join
    obtain ⟨_, _, rfl, t, u⟩ := l.pi_inv
    obtain ⟨_, _, _, _, k, g⟩ := i _ _ r (.red (u.sub _))
    exact ⟨_, _, _, _, .cut .refl r (.feed x d (d.trans (.red t)) k), g⟩

theorem rejected (n : ¬ Answer P Γ a A) (y : R P Γ a V) (c : Conv A V) :
    Defeat P Γ A V := (cannotAgree n y c).defeat c

end FrontierResearch.ResidualCall
