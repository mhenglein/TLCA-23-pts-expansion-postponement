import FrontierResearch.DependentTransportNormalize

namespace FrontierResearch.DependentTransport
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open SupplyReturn (layer layerDev layerPlug layerMono Reaches Allowed)

open Demand (Uses)

theorem Call.passive (g : Call P Γ f a A B) (h : ¬ Uses 0 B)
    (j : ∀ {L b}, f = lam L b → ¬ Uses 0 b) : Done P Γ (app f a) (B.inst a) := by
  obtain ⟨_, y⟩ := g.sorted
  obtain ⟨_, u⟩ := codomain y
  have n := SupplyReturn.noCall g.cod h g.arg
  have k := instantiate u g.input
  by_cases l : NonLam f
  · exact ⟨_, _, .refl, .app g.fn g.arg l, .refl, n, .app g.typed g.input, .inr ⟨_, k⟩⟩
  obtain ⟨L, b, rfl⟩ : ∃ L b, f = lam L b := Classical.byContradiction
    (fun o => l (fun eq => o ⟨_, _, eq⟩))
  obtain ⟨rfl, v, x⟩ := g.openLambda
  exact ⟨_, _, .beta, SupplyReturn.noCall v (j rfl) g.arg, .refl, n, instantiate x g.input,
    .inr ⟨_, k⟩⟩

/-- The normal function can be neutral. A dependent codomain in
    which the parameter is never applied is harmless on that branch. -/
theorem Call.loss (g : Call P Γ f a A B) (h : ¬ Done P Γ (app f a) (B.inst a)) :
    (∃ L b, a = lam L b) ∧ (¬ Allowed a A) ∧ SupplyReturn.Dependent A ∧
    (Uses 0 B ∨ ∃ L b, f = lam L b ∧ Uses 0 b) := by
  have u : ¬ Allowed a A := fun k => h (g.allowed k)
  refine ⟨?_, u, ?_, ?_⟩
  · exact Classical.byContradiction (fun l => u (.nonLam (fun eq => l ⟨_, _, eq⟩) _))
  · rcases SupplyReturn.splitType g.dom with ⟨_, p⟩ | p
    · exact (u ⟨_, .red .refl, .inr (.inr ⟨_, p⟩)⟩).elim
    · exact p
  · exact Classical.byContradiction (fun b => h (g.passive (fun v => b (.inl v))
      (fun e v => b (.inr ⟨_, _, e, v⟩))))

/-- Further distinguish failure to normalize the assignment from
    failure to type a normal reduct of the contractum at that normal type. -/
theorem Call.split (g : Call P Γ f a A B) (h : ¬ Done P Γ (app f a) (B.inst a)) :
    (¬ Reaches P Γ (B.inst a)) ∨
    ∃ b X t, f = lam A b ∧ NF b ∧ R P (A :: Γ) b B ∧
      Red (B.inst a) X ∧ NF X ∧ R P Γ X (sort t) ∧
      ¬ ∃ v, Red (b.inst a) v ∧ NF v ∧ R P Γ v X := by
  apply Classical.or_iff_not_imp_left.mpr
  intro q
  obtain ⟨_, _, r, v, y⟩ := Classical.byContradiction q
  have j : ¬ NonLam f := fun n => h ⟨_, _, .refl, .app g.fn g.arg n, r, v,
    .reduce rfl (.app g.typed g.input) r, .inr ⟨_, y⟩⟩
  obtain ⟨L, b, rfl⟩ : ∃ L b, f = lam L b := Classical.byContradiction
    (fun o => j (fun eq => o ⟨_, _, eq⟩))
  obtain ⟨rfl, k, w⟩ := g.openLambda
  refine ⟨_, _, _, rfl, k, w, r, v, y, ?_⟩
  rintro ⟨_, l, p, z⟩
  exact h ⟨_, _, .trans .beta l, p, r, v, z, .inr ⟨_, y⟩⟩

/-- Prefix closure. The last declaration is tested with exactly
    the older images in the original target. -/
inductive Clear (P : Spec S) (Γ : List (Tm S)) :
    List (Tm S) → (Nat → Tm S) → Prop where
  | nil {σ : Nat → Tm S} : Clear P Γ [] σ
  | cons {Z : List (Tm S)} {A : Tm S} {σ : Nat → Tm S} :
      Clear P Γ Z (tail σ) → (¬ Hit P Γ (tail σ) A) → Clear P Γ (A :: Z) σ

theorem complete (z : Tel P Z) (d : Supply P Z Γ σ) (h : Clear P Γ Z σ) :
    Complete P Z Γ σ := by
  induction z generalizing σ with
  | nil => intro i T l; cases l
  | @cons Z A s z _ x j =>
    cases h with
    | cons older u =>
      have b : Complete P Z Γ _ := j d.older older
      have v := normalize (Subject.sound x) ⟨d.older, b, d.older.ordinary z⟩ u
      intro i T l
      cases l with
      | zero =>
        obtain ⟨_, r, n, t⟩ := v.sorted
        rw [sub_ren]; exact ⟨_, _, r, n, t⟩
      | succ l => rw [sub_ren]; exact b l

theorem specialize (z : Tel P Z) (d : Supply P Z Γ σ) (h : Clear P Γ Z σ)
    (x : D P Z m T) (u : ¬ Hit P Γ σ m) : Done P Γ (m.sub σ) (T.sub σ) :=
  normalize x ⟨d, complete z d h, d.ordinary z⟩ u


end FrontierResearch.DependentTransport
