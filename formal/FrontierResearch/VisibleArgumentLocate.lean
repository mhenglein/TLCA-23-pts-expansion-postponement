import FrontierResearch.VisibleArgumentSwap

namespace FrontierResearch.VisibleArgument
open Tm Regular
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p s t : S}
  {T m K A f g E a b L : Tm S} {σ : Nat → Tm S} {i j k l : Nat} {d : Tm S}

open NormalTelescope (Tel Supply feed skip abs tail finish Rules)
open SingleChange (SomeSort)
open ClosedReturn (Lost)

/-- The remaining arguments, in their original order. -/
inductive Suffix : (Tm S → Tm S) → Prop where
  | nil : Suffix id
  | more {K : Tm S → Tm S} {a : Tm S} :
      Suffix K → NF a → Suffix (fun m => K (app m a))

variable {L' : Tm S → Tm S}

theorem through (h : Suffix L') (w : Swap P Γ f g) : Swap P Γ (L' f) (L' g) := by
  induction h generalizing f g with
  | nil => exact w
  | more _ _ i => exact i (w.app _)

/-- The indexed step specializes the older variables, abstracts the
    younger ones, and has exactly the younger arguments still to come. -/
inductive Position : List (Tm S) → (Nat → Tm S) → Tm S → (Tm S → Tm S) →
    Nat → Tm S → Tm S → (Tm S → Tm S) → Prop where
  | here {A E : Tm S} {Z : List (Tm S)} {σ : Nat → Tm S} {K : Tm S → Tm S} :
      Position (A :: Z) σ E K 0 (A.ren Nat.succ)
        (E.sub (lift (tail σ))) K
  | older {A E T b : Tm S} {Z : List (Tm S)} {σ : Nat → Tm S}
      {K L : Tm S → Tm S} {i : Nat} :
      Position Z (tail σ) (lam A E) (fun m => K (app m (σ 0))) i T b L →
      Position (A :: Z) σ E K (i+1) (T.ren Nat.succ) b L

theorem Position.lookup {K : Tm S → Tm S} (p : Position Z σ E K i T b L') :
    Lookup Z i T := by
  induction p with
  | here => exact .zero
  | older _ j => exact .succ j

def Critical (P : Spec S) (Γ Z : List (Tm S)) (σ : Nat → Tm S) (E : Tm S)
    (K : Tm S → Tm S) :=
  ∃ i T b L, Position Z σ E K i T b L ∧ Suffix L ∧
    SomeSort P Γ (L (app (lam (T.sub σ) b) (σ i))) ∧
    Lost P Γ (L (b.inst (σ i))) ∧ Obstruction P Γ (σ i) (T.sub σ) b

theorem locate (d : Supply P Z Γ σ) (s : Suffix L')
    (h : SomeSort P Γ (L' (feed Z σ ((abs Z E).sub (skip Z σ)))))
    (bad : Lost P Γ (L' (E.sub σ))) : Critical P Γ Z σ E L' := by
  induction Z generalizing σ E L' with
  | nil =>
    obtain ⟨_, _, k, t⟩ := h
    exact (bad k _ t).elim
  | cons A Z ih =>
    have v := d.nf 0 (Nat.zero_lt_succ _)
    by_cases mid : SomeSort P Γ (L' (app ((lam A E).sub (tail σ)) (σ 0)))
    · refine ⟨_, _, _, _, .here, s, ?_, ?_, ?_⟩
      · rw [sub_ren]
        exact mid
      · rw [finish]
        exact bad
      · rw [sub_ren]
        apply Classical.byContradiction
        intro t
        obtain ⟨_, _, k, u⟩ := Swap.sort (through s (contract v t)) mid
        rw [finish] at k
        exact bad k _ u
    · obtain ⟨_, _, _, _, a, l, j, k, g⟩ :=
        ih (E := lam A E) d.older (s.more v) h (SingleChange.lost mid)
      refine ⟨_, _, _, _, .older a, l, ?_, k, ?_⟩ <;> rw [sub_ren]
      · exact j
      · exact g

theorem specialize (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (d : Supply P Z Γ σ) (b : Lost P Γ (E.sub σ)) : Critical P Γ Z σ E id := by
  have y := ActualIdentity.instanceSorted r z x d
  rw [ActualIdentity.applied r z x] at y
  apply locate d .nil _ b
  rw [NormalTelescope.closed (NormalTelescope.closeAbs r z x (z.valid.sorts r.ax))]
  exact ⟨_, _, .refl, y⟩

end FrontierResearch.VisibleArgument
