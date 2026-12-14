import FrontierResearch.DependentReadUse

namespace FrontierResearch.DependentRead
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Tel prod)
open BareResult (Bare)
open Uniqueness (Functional)
open ExtraArgument.Fixed (NF)
open FreshApplied (Fresh Chain)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p q s : S} {A B T V M : Tm S}
  {u v a b c d g h n r w x y z : Tm S} {σ : Nat → Tm S} {i j k l : Nat} {path : Address}
  {μ : Nat → Option Address}

/-- The ordinary type at a slot suffices to disambiguate any R typing.
    The argument and its assignment can both be nonnormalizing. -/
def Decides (P : Spec S) (A : Tm S) :=
  ∀ {Γ σ a V}, D P Γ a (A.sub σ) → R P Γ a V → Conv V (A.sub σ)

theorem functional (u : Functional P) (A : Tm S) : Decides P A :=
  fun x y => Uniqueness.unique u (Subject.sound y) x

theorem ending (w : Fresh P e) (h : Chain e A) : Decides P A := by
  intro Γ σ a V x y
  apply Classical.byContradiction
  intro n
  obtain ⟨p, q, ne, j, _, v⟩ := FreshApplied.clash (Subject.sound y) x n
  have g : q = e := v.unique ⟨_, .refl, h.sub σ⟩
  subst q
  exact ne (w.isolated p j)

inductive Inputs (P : Spec S) : List (Tm S) → Prop where
  | nil : Inputs P []
  | cons {Z A s : _} : Inputs P Z → R P Z A (sort s) → Bare A →
      Decides P A → Inputs P (A :: Z)

theorem bareNormal (l : Bare M) : NF M := by
  induction l with
  | var => exact .var
  | sort => exact .sort
  | prod _ _ i j => exact .pi i j
  | app h _ i j => exact .app i j (by intro _ _ e; cases e; cases h)

theorem Inputs.tel (z : Inputs P Z) : Tel P Z := by
  induction z with
  | nil => exact .nil
  | cons _ x b _ j =>
    exact .cons j (bareNormal b) x

theorem Inputs.lookup (z : Inputs P Z) (k : Lookup Z i A) :
    i < Z.length ∧ Decides P A := by
  induction z generalizing i A with
  | nil => cases k
  | cons _ _ _ d j =>
    have wk {T : Tm S} (h : Decides P T) : Decides P (sh T) := by
      intro Γ σ a V x y
      rw [sh, sub_ren] at x ⊢
      exact h x y
    cases k with
    | zero => exact ⟨Nat.zero_lt_succ _, wk d⟩
    | succ l => exact ⟨Nat.succ_lt_succ (j l).1, wk (j l).2⟩

theorem rebuild (z : Inputs P Z) (b : Bare B) (x : R P Z B (sort e))
    (c : ∀ i, i < Z.length → ∃ path, μ i = some path) : Rebuild P e Z μ B := by
  intro Γ σ _ v d r
  apply (VisibleArgument.bare x b v (σ := σ) ?_).normal NF.sort
  intro i A k
  obtain ⟨l, h⟩ := z.lookup k
  obtain ⟨_, p⟩ := c i l
  obtain ⟨_, u⟩ := r p
  exact ⟨_, u, h (d.vars k) u⟩

end FrontierResearch.DependentRead
