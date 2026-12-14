import BelowLocate

namespace FrontierResearch.BelowDomain
open Tm Regular Uniqueness SortPaths DomainLists
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m n f a A B C T U V W X Y : Tm S} {p q s t i j : S} {k : Nat}

/-- Only the indicated number of binders matter. The expression
    after the last one has no typing or normalization requirement. -/
inductive Prefix (P : Spec S) : List (Tm S) → Tm S → Nat → Prop where
  | stop {Γ : List (Tm S)} {m : Tm S} : Prefix P Γ m 0
  | more {Γ : List (Tm S)} {m A n : Tm S} {s : S} {k : Nat} :
      Red m (lam A n) → NF A → R P Γ A (sort s) → Prefix P (A :: Γ) n k →
      Prefix P Γ m (k + 1)

theorem Prefix.before (g : Prefix P Γ n k) (r : Red m n) : Prefix P Γ m k := by
  cases g with
  | stop => exact .stop
  | more d w x y => exact .more (r.trans d) w x y

/-- The weak input is a single ordinary product-chain typing.
    The terminal and each normal annotation can be retyped in R. -/
theorem Prefix.form (g : Prefix P Γ m k) (l : Layers V k) (h : D P Γ m V)
    (v : D P Γ V (sort t)) (ok : Valid P .only Γ) : ∃ W, Red V W ∧ R P Γ W (sort t) := by
  induction g generalizing V t with
  | stop =>
    cases l with
    | endAt =>
      cases view v with
      | ax a c =>
        cases sortEq c
        exact ⟨_, .refl, ok.sorts a⟩
  | @more Γ m A b s k r n a _ ih =>
    cases l with
    | @more X C _ u =>
      cases view (Subject.reduction h r) with
      | abs f _ e =>
        have z : Red X A := n.down (piParts e).1.symm
        cases view (Subject.reduction v (.pi z .refl)) with
        | prod i j w c =>
          cases sortEq c
          have y := Has.conv rfl f j (piParts e).2
          obtain ⟨_, d, q⟩ := ih u y j (ok.extend a)
          exact ⟨_, .pi z d, .prod (n.retype a i) q w⟩

theorem Blocked.loss (h : Blocked P Γ A m B C s i j t) (d : Red C V)
    (g : R P (A :: Γ) m V) : ∀ ⦃W⦄, Red V W → ¬ R P (A :: Γ) W (sort j) :=
  fun _ r w => h.never (.symm (.red (d.trans r))) (.reduce rfl g r)
    (.prod h.annotation w h.rule)

/-- The same positive depth works for every choice of alternative
    assignment below C, not just the first answer from inference. -/
theorem Blocked.forces (h : Blocked P Γ A m B C s i j t) :
    ∃ k, Spine m (k + 1) ∧ Layers B (k + 1) ∧ (¬ Prefix P (A :: Γ) m (k + 1)) ∧
      ∀ ⦃V⦄, Red C V → R P (A :: Γ) m V →
        Layers V (k + 1) ∧ D P (A :: Γ) V (sort j) ∧
        ∀ ⦃W⦄, Red V W → ¬ R P (A :: Γ) W (sort j) := by
  obtain ⟨k, p⟩ := DomainLists.split h.source h.second h.separate
  have bad : ¬ Prefix P (A :: Γ) m k := by
    intro f
    obtain ⟨V, d, r⟩ := h.body
    obtain ⟨_, u, w⟩ := f.form (p.layers r) (Subject.sound r)
      (Subject.reduction h.goal d) (valid r)
    exact h.loss d r u w
  cases k with
  | zero => exact (bad .stop).elim
  | succ k =>
    exact ⟨k, p, p.layers h.source, bad, fun _ d r =>
      ⟨p.layers r, Subject.reduction h.goal d, h.loss d r⟩⟩

end FrontierResearch.BelowDomain
