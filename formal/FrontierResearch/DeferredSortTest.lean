import FrontierResearch.DeferredSortSubst
import FrontierResearch.SortArgumentFixed

namespace FrontierResearch.DeferredSort
open Tm Regular BareResult
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {T U V X Y A B L m a b f : Tm S} {s p q : S} {n k : Nat} {σ : Nat → Tm S}
open Uniqueness SortPaths SortWitness

/-- A real product site, with an assignment that cannot be sorted again
    at the required sort, even after an arbitrary further reduction. -/
def Lost (P : Spec S) (Γ : List (Tm S)) (U : Tm S) (q : S) :=
  ∃ Δ L T m p s, Γ = L :: Δ ∧ R P Δ L (sort p) ∧ P.rule p q s ∧
    R P Γ T (sort q) ∧ Red T U ∧ R P Γ m U ∧
    ∀ V, Red U V → ¬ R P Γ V (sort q)

/-- In each specification the local obligation is exact, independently
    of the sufficiency argument for any one substitution. -/
theorem criterion : EP P ↔ ∀ Γ U, Need P Γ U := by
  constructor
  · intro ep Γ U _ _ _ _ _ _ _ _ _ _ w r _
    exact ⟨_, .refl, Repair.exactSort
      (Repair.drop (ep _ _ _ (Subject.reduction (Subject.sound w) r)))⟩
  · intro all
    apply Repair.criterion.mpr
    intro Γ A b B C s _ _ d r h
    obtain ⟨_, _, x, y, j⟩ := Pair.form h
    obtain ⟨_, t, z⟩ := all _ _ rfl x j y r d
    exact ⟨_, _, .red (r.trans t), .reduce rfl d t, .prod x z j⟩

theorem Lost.ordinary (h : Lost P Γ U q) (r : Red U V) : D P Γ V (sort q) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, w, t, _⟩ := h
  exact Subject.reduction (Subject.sound w) (t.trans r)

theorem Lost.notBare (h : Lost P Γ U q) (r : Red U V) : ¬ Bare V := by
  have d := h.ordinary r
  obtain ⟨_, _, _, _, _, _, _, _, _, w, _, _, no⟩ := h
  exact fun b => no _ r (b.restore (valid w) d)

/-- With reflection, even a typing after erasing all sort labels
    would recover the exact missing sort on this very reduct. -/
theorem Lost.noErased (h : Lost P Γ U q) (c : Reforms P) (r : Red U V) :
    ¬ HeadCall.CanType Delay.P (Γ.map Collapse.erase) (Collapse.erase V) := by
  rintro ⟨_, y⟩
  obtain ⟨_, d, e, _⟩ := Reflection.reflection c (h.ordinary r) y
  obtain ⟨_, l, t⟩ := e.join
  cases t.fromSort
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, no⟩ := h
  exact no _ r (.reduce rfl d l)

theorem Lost.applied (h : Lost P Γ U q) (c : Reforms P) (r : Red U V) :
    ¬ SortArgument.NoAppliedBody V := by
  intro b
  have d := h.ordinary r
  obtain ⟨_, _, _, _, _, _, _, _, _, w, _, _, no⟩ := h
  exact no _ r (Repair.exactSort (SortArgument.infer c (valid w) d b))

/-- One obstruction in an extension of the very same prefix. -/
def Miss (P : Spec S) (Γ : List (Tm S)) (A : Tm S) :=
  ∃ Δ k σ U q, MapTo P .ordinary Γ Δ σ ∧ Over 0 k Γ Δ σ ∧ 0 < k ∧
    ListAt P Δ (A.sub σ) U ∧ Lost P Δ U q

theorem missing : ¬ Safe P 0 Γ A ↔ Miss P Γ A := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    intro Δ k σ e w U l more Ξ L T m p q s eq x j y r d
    apply Classical.byContradiction
    intro fail
    exact no ⟨_, _, _, _, _, e, w, more, l, _, _, _, _, _, _, eq, x, j, y, r, d,
      fun V v z => fail ⟨_, v, z⟩⟩
  · rintro ⟨_, _, _, _, _, e, w, more, l, _, _, _, _, _, _, eq, x, j, y, r, d, no⟩ h
    obtain ⟨_, t, b⟩ := h e w l more eq x j y r d
    exact no _ t b

theorem locate (d : R P (A :: Γ) b B) (g : R P Γ a X) (c : Conv A X)
    (bad : ¬ Repair.Infer P Γ (b.inst a) (B.inst a)) : Miss P Γ A :=
  missing.mp fun h => bad (substitute h c d g)

theorem ofBare (h : Stable P 0 Γ A) : Safe P 0 Γ A := by
  intro Δ k σ e w U l _ _ _ _ _ _ _ _ _ _ _ y r _
  have v : Keeps 0 0 σ := fun i _ => ⟨i+k,Nat.zero_le _,w.fixed i⟩
  obtain ⟨_, t, b⟩ := h e v l
  exact ⟨_, t, b.restore (valid y) (Subject.reduction (Subject.sound y) (r.trans t))⟩

theorem ofSyntax (c : Reforms P)
    (h : ∀ ⦃Δ k σ⦄, MapTo P .ordinary Γ Δ σ → Over 0 k Γ Δ σ → 0 < k →
      ∀ ⦃U⦄, ListAt P Δ (A.sub σ) U → ∃ V, Red U V ∧ SortArgument.NoAppliedBody V) :
    Safe P 0 Γ A := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_, _, _, _, _, e, w, more, l, t⟩ := missing.mp bad
  obtain ⟨_, r, b⟩ := h e w more l
  exact t.applied c r b

/-- Q041 asks for the old bare endpoint only at product exposures. -/
def ProductsOnly (P : Spec S) (Γ : List (Tm S)) (A : Tm S) :=
  ∀ ⦃Δ σ⦄, MapTo P .ordinary Γ Δ σ → Keeps 0 0 σ →
    ∀ ⦃U X Y⦄, ListAt P Δ (A.sub σ) U → Red U (pi X Y) → ∃ V, Red U V ∧ Bare V

/-- Suppose the Q041 product test holds but Safe fails. In a positive
    extension of the same prefix, a nonempty list reaches an inhabited
    endpoint. Each reduct is an application containing a lambda. -/
theorem terminal (prod : Red A (pi L Y)) (test : ProductsOnly P Γ A)
    (bad : Miss P Γ A) :
    ∃ Δ k σ X B a U q, MapTo P .ordinary Γ Δ σ ∧ Over 0 k Γ Δ σ ∧ 0 < k ∧
      Conv (A.sub σ) (pi X B) ∧ D P Δ a X ∧ ListAt P Δ (B.inst a) U ∧
      Lost P Δ U q ∧ Active P q ∧
      ∀ V, Red U V → (∃ f b, V = app f b) ∧ ¬ Bare V := by
  obtain ⟨Δ, k, σ, U, q, e, w, more, l, h⟩ := bad
  have v : Keeps 0 0 σ := fun i _ => ⟨i+k,Nat.zero_le _,w.fixed i⟩
  have n : NoPi U := by
    intro X E r
    obtain ⟨_, t, b⟩ := test e v l r
    exact h.notBare t b
  have all : ∀ V, Red U V → (∃ f b, V = app f b) ∧ ¬ Bare V := by
    intro V r
    have no := h.notBare r
    refine ⟨?_, no⟩
    cases V with
    | sort => exact (no .sort).elim
    | var => exact (no .var).elim
    | pi => exact (n r).elim
    | lam => exact (noLambda (h.ordinary r)).elim
    | app => exact ⟨_, _, rfl⟩
  have act : Active P q := by
    obtain ⟨_, _, eq⟩ := (all U .refl).1
    exact active (eq ▸ h.ordinary .refl)
  cases l with
  | nil c =>
    obtain ⟨_, r, t⟩ := (c.symm.trans (.red (prod.sub σ))).join
    obtain ⟨_, _, rfl, _⟩ := Red.pi_inv t
    exact (n r).elim
  | arg c d l => exact ⟨_, _, _, _, _, _, _, _, e, w, more, c, d, l, h, act, all⟩

end FrontierResearch.DeferredSort
