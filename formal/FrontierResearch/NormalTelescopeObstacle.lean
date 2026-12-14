import FrontierResearch.NormalTelescopeSubstitution

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)

open Demand (Uses)

/-- A normal term stays normal when all the lambda images occur
    outside function position, including under the annotations. -/
theorem passiveAt (n : NF m) (v : ∀ i, NF (σ i))
    (b : ∀ i, Uses i m → NonLam (σ i)) : NF (m.sub σ) := by
  have up {σ : Nat → Tm S} (v : ∀ i, NF (σ i)) : ∀ i, NF (lift σ i) := by
    rintro (_ | i)
    · exact .var
    · exact (v i).ren _
  induction n generalizing σ with
  | var => exact v _
  | sort => exact .sort
  | lam _ _ x y | pi _ _ x y =>
    constructor
    · exact x v (fun i u => b i (.inl u))
    · apply y (up v)
      rintro (_ | i) k
      · intro _ _ h; cases h
      · exact NonLam.ren (b i (.inr k)) _
  | @app f a _ _ l x y =>
    refine .app (x v (fun i u => b i (.inr (.inl u)))) (y v (fun i u => b i (.inr (.inr u)))) ?_
    cases f with
    | var => exact b _ (.inl rfl)
    | lam => exact (l rfl).elim
    | _ => intro _ _ h; cases h

theorem Tel.normalLookup (z : Tel P Z) (l : Lookup Z i A) : NF A := by
  induction z generalizing i A with
  | nil => cases l
  | cons _ n _ j =>
    cases l with
    | zero => exact n.ren _
    | succ g => exact (j g).ren _

theorem olderUse (l : Lookup Z i A) (h : Uses j A) : i < j := by
  induction l generalizing j with
  | zero =>
    obtain ⟨_, rfl, _⟩ := Demand.fromRen h
    exact Nat.zero_lt_succ _
  | succ _ j =>
    obtain ⟨_, rfl, g⟩ := Demand.fromRen h
    exact Nat.succ_lt_succ (j g)

def Obstacle (P : Spec S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) :=
  ∃ i A j L b, Lookup Z i A ∧ (¬ R P Γ (σ i) (A.sub σ)) ∧
    i < j ∧ j < Z.length ∧ Uses j A ∧ σ j = lam L b

theorem obstacle (z : Tel P Z) (d : Supply P Z Γ σ) (x : R P Z m T)
    (loss : ¬ R P Γ (m.sub σ) (T.sub σ)) : Obstacle P Z Γ σ := by
  apply Classical.byContradiction
  intro clear
  refine loss (transport x ⟨d.valid, ?_⟩)
  intro i A l
  obtain ⟨_, u, c⟩ := d.get l
  by_cases haveIt : R P Γ (σ i) (A.sub σ)
  · exact haveIt
  let τ := fun j => if j < Z.length then σ j else var j
  obtain ⟨_, a⟩ := FailedReturn.assigned z.valid l
  have h : NF (A.sub σ) := by
    rw [scope a σ τ (by intro j hj; simp only [τ, if_pos hj])]
    apply passiveAt (z.normalLookup l)
    · intro j
      unfold τ
      split
      · exact d.nf _ ‹_›
      · exact .var
    · intro j use L b eq
      unfold τ at eq
      split at eq
      · exact clear ⟨_, _, _, _, _, l, haveIt, olderUse l use, ‹_›, use, eq⟩
      · cases eq
  exact .reduce rfl u (h.down c)

theorem Blocks.fixed {k} (d : Blocks P Z Γ σ) (l : k < Γ.length) : σ k = var k := by
  induction d generalizing k with
  | base => cases l
  | more _ _ _ j =>
    cases k with
    | zero => rfl
    | succ i => rw [lift, j (Nat.lt_of_succ_lt_succ l)]; rfl

theorem closedParameter (d : Blocks P Z Γ σ) (o : Obstacle P Z Γ σ) :
    ∃ j L b, Γ.length ≤ j ∧ j < Z.length ∧ σ j = lam L b := by
  obtain ⟨_, _, j, _, _, _, _, _, k, _, eq⟩ := o
  refine ⟨_, _, _, ?_, k, eq⟩
  apply Nat.le_of_not_lt
  intro l
  rw [d.fixed l] at eq
  cases eq
end FrontierResearch.NormalTelescope
