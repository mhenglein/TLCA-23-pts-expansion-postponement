import FrontierResearch.DependentReadShift

namespace FrontierResearch.DependentRead
open Tm Regular
open ContextStep (sh)
open FreshApplied (Fresh)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p s t : S} {A B X Y T U V W M : Tm S}
  {u v a c d g h r w x y z : Tm S} {j k l : Nat}

/-- Composition is needed at nested contractions. The intermediate
    assignments need not have any sorting. -/
inductive Steps (P : Spec S) (e : S) (Γ : List (Tm S)) : Tm S → Tm S → Prop where
  | nil {T : _} : Steps P e Γ T T
  | cons {T U V : _} : Trace P e Γ T U → Steps P e Γ U V → Steps P e Γ T V

theorem Steps.conv (h : Steps P e Γ T U) : Conv T U := by
  induction h with
  | nil => exact .red .refl
  | cons x _ j => exact x.conv.trans j

theorem Steps.snoc (h : Steps P e Γ T U) (d : Trace P e Γ U V) : Steps P e Γ T V := by
  induction h with
  | nil => exact .cons d .nil
  | cons x _ j => exact .cons x (j d)

theorem Steps.sort (h : Steps P e Γ T U) (w : Fresh P e) (x : R P Γ T (Tm.sort s)) :
    R P Γ U (Tm.sort s) := by
  induction h with
  | nil => exact x
  | cons d _ j => exact j (d.sorted w x)

theorem Steps.cod (h : Steps P e (A :: Γ) T U) (x : R P Γ A (Tm.sort s)) :
    Steps P e Γ (pi A T) (pi A U) := by
  induction h with
  | nil => exact .nil
  | cons d _ j => exact .cons (.cod (Subject.sound x) d) j

theorem Steps.up (h : Steps P e Γ T U) (x : R P Γ A (Tm.sort s)) :
    Steps P e (A :: Γ) (sh T) (sh U) := by
  induction h with
  | nil => exact .nil
  | cons d _ j => exact .cons (d.up x) j

theorem Steps.project (h : Steps P e Γ T U) (r : Red T V) :
    ∃ W, Steps P e Γ V W ∧ Red U W := by
  induction h generalizing V with
  | nil => exact ⟨_, .nil, r⟩
  | cons x _ j =>
    obtain ⟨_, t, u⟩ := x.project r
    obtain ⟨_, z, v⟩ := j u
    exact ⟨_, .cons t z, v⟩

theorem Steps.expose (u : Steps P e Γ (pi A B) U) (h : D P Γ a V) (p : Conv V A) :
    ∃ X Y, U = pi X Y ∧ Conv V X ∧ Steps P e Γ (B.inst a) (Y.inst a) := by
  generalize eq : pi A B = M at u
  induction u generalizing A B with
  | nil => exact ⟨_, _, eq.symm, p, .nil⟩
  | cons d _ j =>
    rw [← eq] at d
    obtain ⟨_, _, k, l, w⟩ := d.expose h p
    obtain ⟨_, _, g, c, y⟩ := j l k.symm
    exact ⟨_, _, g, c, .cons w y⟩

end FrontierResearch.DependentRead
