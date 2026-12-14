import FrontierResearch.DomainDescentCover

namespace FrontierResearch.DomainDescent
open Tm Regular
open NormalTelescope (feed)
open FreshApplied (Fresh)
open DependentRead (Allows)
open ResidualCall (Source Mark Returns Fits Answer)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e s t : S} {A L T U V W G : Tm S}
  {u v a b c d g h m n r w x y z : Tm S} {σ τ : Nat → Tm S} {i j k l : Nat} {H : Source S}

/-- A domain works after arbitrary substitutions, even raw ones.
    Only a requested R-sorted reduct with a real supply is tested. -/
def Safe (P : Spec S) (L : Tm S) :=
  ∀ {σ A Γ s V a}, Red (L.sub σ) A → R P Γ A (sort s) → Red A V → R P Γ a V → Answer P Γ a A

theorem stable (P : Spec S) : Stable (Safe P) where
  sub h σ := by
    intro τ A Γ s V a r
    rw [sub_sub] at r
    exact h r
  red h r := fun {σ _ _ _ _ _} u => h ((r.sub σ).trans u)

theorem allows (w : Fresh P e) (k : Allows P e L) : Safe P L := by
  intro σ A Γ s V a r _ d y
  exact .ofOutput w (k r y (.symm (.red d)))

theorem safeReturn (k : Safe P H.ann) : Returns P H := by
  apply @Classical.byContradiction (Returns P H)
  intro n
  obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, t, _⟩, x, _, y, l, _, _, _, _, g, _⟩ :=
    ResidualCall.fail n
  obtain ⟨_, u⟩ := domain x
  exact g (k t u l y)

abbrev Good (P : Spec S) := Cover (Safe P)

theorem subjectStep (u : Good P m) (x : R P Γ m T) (t : Erasing.One m n) :
    ∃ U, Red T U ∧ R P Γ n U := by
  obtain ⟨H, h⟩ := locate t
  exact ResidualCall.preserve (safeReturn (H := H.over Γ) (u.site h)) x (h.mark (Subject.sound x))

theorem subject (u : Good P m) (x : R P Γ m T) (t : Red m n) :
    ∃ U, Red T U ∧ R P Γ n U := by
  suffices Good P n ∧ ∃ U, Red T U ∧ R P Γ n U from this.2
  apply Erasing.iterate (G := fun z => Good P z ∧ ∃ U, Red T U ∧ R P Γ z U)
    _ t ⟨u, _, .refl, x⟩
  rintro _ _ d ⟨g, _, l, y⟩
  obtain ⟨_, r, a⟩ := subjectStep g y d
  exact ⟨g.red (stable P) d.red, _, l.trans r, a⟩

theorem keep (u : Good P m) (x : R P Γ m (sort s)) (t : Red m n) :
    R P Γ n (sort s) := Repair.exactSort (subject u x t)

theorem markFits (j : Returns P H) (h : Mark P H Γ A V) (x : D P Γ A (sort s)) :
    Fits P Γ A V := by
  refine ⟨.red h.red, ?_⟩
  intro b
  generalize e : V = W at h
  have r : Red V W := by rw [e]; exact .refl
  clear e
  induction b generalizing W s with
  | move u _ i => exact i (transport x u) _ (h.move x u) (r.sub _)
  | cut t _ i =>
    obtain ⟨_, k, d⟩ := h.project t x
    exact i (Subject.reduction x t) _ k (r.trans d)
  | test v _ i => exact i _ r (ResidualCall.keepSort j v h) x _ h .refl
  | feed u t _ i =>
    obtain ⟨_, l⟩ := domain x
    obtain ⟨_, k⟩ := codomain x
    have w := Has.conv rfl u l t
    cases h with
    | pi _ g => exact i _ _ r (instantiate k w) _ (g.inst (.id _) k w) .refl

theorem fits (u : Good P A) (x : D P Γ A (sort s)) (c : Conv A V) : Fits P Γ A V := by
  obtain ⟨_, l, t⟩ := c.join
  apply Fits.expand _ t
  apply Classical.byContradiction
  intro k
  obtain ⟨_, _, H, r, z, _, h, m⟩ := cut (Q := Fits P Γ A) l .same k
  have g := Subject.reduction x r
  exact m (h.trans (markFits (safeReturn (H := H.over Γ) ((u.red (stable P) r).site z)) (z.mark g) g))

end FrontierResearch.DomainDescent
