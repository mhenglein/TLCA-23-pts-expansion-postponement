import FrontierResearch.RigidPrefixRise

namespace FrontierResearch.RigidPrefix
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {p t : S} {A B X V : Tm S}
  {u a b f g h m n r w y z : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

/-- At an innermost rejected annotation, some genuine new image has
    to import a lambda even though the annotation itself is covered. -/
def Import (P : Spec S) (k : Nat) (A : Tm S) :=
  Covered P k A ∧ ¬ Rigid k A ∧
    ∃ l σ V i j, Fixes k l σ ∧ Red (A.sub σ) V ∧ ¬ Fits P l (A.sub σ) V ∧
      i < k ∧ Visit P l σ i A j ∧ ¬ Covered P l (σ i)

theorem intrusion (z : Covered P k A) (h : ¬ Accept P k A) : Import P k A := by
  refine ⟨z, fun g => h (z.accept g), ?_⟩
  apply Classical.byContradiction
  intro n
  apply h
  intro l σ V f r
  apply Classical.byContradiction
  intro m
  have w : weight P k A < weight P l (A.sub σ) := by
    rw [(zero P _ _).mpr z]
    by_cases p : weight P l (A.sub σ) = 0
    · exact (m (((zero P _ _).mp p).fits r)).elim
    omega
  obtain ⟨_, _, t, u, y, _⟩ := (rising f w).used f
  exact n ⟨_, _, _, _, _, f, r, m, t, u, y⟩

/-- Visit a written lambda. Only moving into a body adds a binder. -/
inductive Inside (P : Spec S) : Nat → Tm S → Prop
  | here {k A b : _} : Import P k A → Inside P k (lam A b)
  | funPos {k f a : _} : Inside P k f → Inside P k (app f a)
  | arg {k f a : _} : Inside P k a → Inside P k (app f a)
  | ann {k A b : _} : Inside P k A → Inside P k (lam A b)
  | body {k A b : _} : Inside P (k+1) b → Inside P k (lam A b)
  | dom {k A B : _} : Inside P k A → Inside P k (pi A B)
  | cod {k A B : _} : Inside P (k+1) B → Inside P k (pi A B)

theorem written (h : ¬ Covered P k m) : Inside P k m := by
  induction m generalizing k with
  | var => exact (h .var).elim
  | sort => exact (h .sort).elim
  | app f a i j =>
    by_cases y : Covered P k f
    · exact .arg (j fun t => h (.app y t))
    exact .funPos (i y)
  | pi A B i j =>
    by_cases y : Covered P k A
    · exact .cod (j fun t => h (.pi y t))
    exact .dom (i y)
  | lam A b i j =>
    by_cases y : Covered P k A
    · by_cases z : Accept P k A
      · exact .body (j fun t => h (.lam z y t))
      exact .here (intrusion y z)
    exact .ann (i y)

theorem Refusal.written (h : Refusal P k Γ A a V) (g : Fits P k A X) :
    Inside P k X :=
  RigidPrefix.written fun z => h.unprepared ⟨_, g, z⟩

theorem Refusal.inner (h : Refusal P k Γ A a V) : Inside P k A :=
  h.written .same

theorem Refusal.earlier (h : Refusal P k Γ A a V) (r : Red X A) :
    Inside P k X :=
  RigidPrefix.written fun z => h.unprepared (z.red r).prepared

end FrontierResearch.RigidPrefix
