import FrontierResearch.VisibleArgumentLocate

namespace FrontierResearch.VisibleArgument
open Tm Regular
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e t : S}
  {T m n A I g B X V W a b L : Tm S} {σ τ : Nat → Tm S} {i j k l : Nat} {d : Tm S}

open NormalTelescope (Tel Supply Blocks Rules seven sevenNF sevenFixed system)
open ClosedReturn (Lost)
open SingleChange (SomeSort)
open Demand (Uses)

theorem Obstruction.head (h : Obstruction P Γ a A b) (y : R P Γ a T) (u : Conv T A)
    (r : Red T (pi X B)) : ¬ Products P Γ i X B :=
  fun w => h.miss (.inl (fit w (.reduce rfl y r) (u.symm.trans (.red r))))

theorem Obstruction.older (h : Obstruction P Γ (σ i) (A.sub σ) b)
    (z : Tel P Z) (d : Blocks P Z Γ σ) (l : Lookup Z i A) :
    ∃ j L m, i < j ∧ Γ.length ≤ j ∧ j < Z.length ∧ Uses j A ∧ σ j = lam L m := by
  apply Classical.byContradiction
  intro fail
  let τ := fun j => if j < Z.length then σ j else var j
  obtain ⟨_, a⟩ := FailedReturn.assigned z.valid l
  have n : NF (A.sub σ) := by
    rw [NormalTelescope.scope a σ τ (by intro j hj; simp only [τ, if_pos hj])]
    apply NormalTelescope.passiveAt (z.normalLookup l)
    · intro j
      unfold τ
      split
      · exact d.supply.nf _ ‹_›
      · exact .var
    · intro j u L m eq
      unfold τ at eq
      split at eq
      · refine fail ⟨_, _, _, NormalTelescope.olderUse l u, ?_, ‹_›, u, eq⟩
        exact Nat.le_of_not_lt (fun v => by rw [d.fixed v] at eq; cases eq)
      · cases eq
  obtain ⟨_, v, w⟩ := d.supply.get l
  exact h.miss (.inr (DependentDomain.exactFit (.reduce rfl v (n.down w))))

theorem Obstruction.fault (h : Obstruction P Γ a A b) (y : R P Γ a T) (u : Conv T A) :
    DependentDomain.Barrier A ∨ DependentDomain.Shortage P Γ A :=
  DependentDomain.fault y u fun w => h.miss (.inr w)

variable {lo : Nat}

/-- A failed specialized step on precisely the supply used by the
    closed identity call. It need not have the index of the first
    declaration change in the unspecialized C096 test. -/
def Failure (P : Spec S) (e : S) (lo : Nat) :=
  ∃ Z Γ σ, Tel P Z ∧ Blocks P Z Γ σ ∧ lo < Γ.length ∧ 2 ≤ Γ.length ∧
    R P Z (seven e) (sort e) ∧ (seven e).sub σ = seven e ∧
    Lost P Γ ((seven e).sub σ) ∧
    R P [] (ActualIdentity.call e Z Γ σ (seven e)) (sort e) ∧
    Lost P [] (dev (ActualIdentity.call e Z Γ σ (seven e))) ∧
    Critical P Γ Z σ (seven e) id

theorem force (r : Rules P e) (h : ¬ NormalTelescope.Seven P e lo) : Failure P e lo := by
  apply Classical.byContradiction
  intro k
  apply h
  intro Z Γ σ W V z d l x
  apply Classical.byContradiction
  intro u
  have b : Lost P (V :: W :: Γ) ((seven e).sub σ) := by
    rw [sevenFixed d]
    intro _ g _ a
    cases (sevenNF e).frozen g
    exact u ⟨_, a⟩
  exact k ⟨_, _, _, z, d, l, by simp, x, sevenFixed d, b,
    ActualIdentity.typed r z x d.supply,
    SingleChange.lostRed (ActualIdentity.actual r z x (sevenNF e) d.supply b)
      (Par.beta (A := ActualIdentity.old Z (seven e)) (.id _) (.id _)).triangle.red,
    specialize r z x d.supply b⟩

theorem Failure.notEP (h : Failure P e lo) : ¬ EP P := by
  obtain ⟨_, _, _, z, d, _, _, x, _, k, _⟩ := h
  intro ep
  obtain ⟨_, _, r, v⟩ := NormalTelescope.ordinaryInstance ep z x (sevenNF e) d.supply
  exact k r _ v

theorem universal (lo : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Failure system none lo :=
  ⟨fun h => force NormalTelescope.rules (fun t => h ((NormalTelescope.universalSeven lo).mpr t)),
    fun d h => d.notEP (NormalTelescope.systemEP h)⟩

theorem single (lo : Nat) : (¬ EP Delay.P) ↔ Failure Delay.P () lo :=
  ⟨fun h => force NormalTelescope.starRules (fun t => h ((NormalTelescope.singleSeven lo).mpr t)),
    Failure.notEP⟩

end FrontierResearch.VisibleArgument
