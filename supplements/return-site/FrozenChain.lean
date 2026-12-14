import FrozenCarry

namespace FrontierResearch.Frozen
open Tm Regular
open NormalTelescope (applyConv)
open Uniqueness (piParts)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {G Γ Δ Z : List (Tm S)} {s t : S} {A B X Y T U V W F : Tm S}
  {u v a b c f g h n r x y z m : Tm S} {σ τ : Nat → Tm S} {i j l : Nat}
open Uniqueness (view)
open ResidualCall (Source Site call reflMap)
variable {H : Source S} {d M N : Tm S} {ρ : Nat → Nat} {p q o : S}

/-- Record the step in the current extended ambient context.
    A single substitution fixes G in all three components. -/
def Link (P : Spec S) (G : List (Tm S)) (I J : Source S) :=
  ∃ Γ A b a T V X Y H s, From P G I Γ A b a ∧
    R P (Γ ++ G) (app (lam A b) a) T ∧ ¬ Answer P G Γ (b.inst a) T ∧
    R P (Γ ++ G) A (sort s) ∧ R P (Γ ++ G) a V ∧ ¬ Answer P G Γ a A ∧
    Red A X ∧ Site H X Y ∧ Red Y V ∧ ¬ Answer P G Γ a X ∧
    Answer P G Γ a Y ∧ Block P G Γ X Y ∧ J = H.over Γ

theorem next (k : ¬ Returns P G H) :
    ∃ J, Link P G H J ∧ ¬ Returns P G J := by
  have g : ∃ Γ A b a T, From P G H Γ A b a ∧ R P (Γ ++ G) (app (lam A b) a) T ∧
      ¬ Answer P G Γ (b.inst a) T := by
    apply Classical.byContradiction
    exact fun no => k fun h x => Classical.byContradiction fun u => no ⟨_, _, _, _, _, h, x, u⟩
  obtain ⟨Γ, A, b, a, T, fr, x, bad⟩ := g
  obtain ⟨V, _, f, y, t⟩ := Pair.appInv x
  obtain ⟨_, _, l, m, w⟩ := Repair.generation f
  obtain ⟨_, _, eq, z, r⟩ := l.pi_inv
  cases eq
  obtain ⟨_, h⟩ := domain w
  have n : ¬ Answer P G Γ a A := fun u => bad ((replace m u).cut ((r.sub _).trans t))
  have pos : Answer P G Γ a V := ⟨_, .same, y⟩
  obtain ⟨X, Y, J, d, j, p, o, q⟩ :=
    DomainDescent.cut (Q := fun U => ¬ Answer P G Γ a U) z n (fun i => i pos)
  have yes := Classical.byContradiction q
  have b₀ : Block P G Γ X Y := by
    apply Classical.byContradiction
    intro u
    obtain ⟨_, v, a⟩ := yes
    exact o ⟨_, (show Fits P G Γ X Y from ⟨.red j.event.one.red, u⟩).trans v, a⟩
  have dx := Subject.reduction (Subject.sound h) d
  exact ⟨J.over Γ, ⟨_, _, _, _, _, _, _, _, _, _, fr, x, bad, h, y, n,
    d, j, p, o, yes, b₀, rfl⟩, fun ret => (markFits ret (mark j dx) dx).win b₀⟩

def Chain (P : Spec S) (G : List (Tm S)) (H : Source S) :=
  ∃ c : Nat → Source S, c 0 = H ∧ ∀ i, (¬ Returns P G (c i)) ∧ Link P G (c i) (c (i+1))

theorem infinite (k : ¬ Returns P G H) : Chain P G H := by
  let W := {h : Source S // ¬ Returns P G h}
  have d : ∀ x : W, ∃ y : W, Link P G x.val y.val := by
    intro x
    obtain ⟨y, t, g⟩ := next x.property
    exact ⟨⟨y, g⟩, t⟩
  let c : Nat → W := Nat.rec ⟨H, k⟩ (fun _ x => Classical.choose (d x))
  exact ⟨fun i => (c i).val, rfl, fun i => ⟨(c i).property, Classical.choose_spec (d (c i))⟩⟩

/-- G is precisely the context of the original loss. No extra
    variables are protected by assumption as the sequence continues. -/
theorem chain (x : R P G (app (lam A b) a) T) (n : ¬ HeadCall.CanType P G (b.inst a)) :
    Chain P G ⟨[], A, b, a⟩ := by
  apply infinite
  intro h
  obtain ⟨_, _, y⟩ := h (Γ := []) (.start (valid (Subject.sound x))) x
  exact n ⟨_, y⟩

theorem kept {E L c : Tm S} (h : InteriorSupply.Survives P G Δ σ E A L c) :
    Chain P G ⟨[], L, c, σ Δ.length⟩ := by
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, x, k, _⟩, _⟩ := h
  exact chain x (fun t => k ⟨_, .refl, t⟩)

end FrontierResearch.Frozen
