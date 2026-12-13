import FrontierResearch.CompatibleSubstitutions.Nested

namespace FrontierResearch.CompatibleSubstitutions.Nested
open Tm Regular ContextStep ContextInput OneHead Universal
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {a V T E A B c L : Tm S} {e : S}

/-- One nested layer. The domain of g may depend on any older variables.
    The codomain B lives under one more binder. -/
structure Layer (P : Spec S) (e : S) (Γ : List (Tm S)) (A B c T : Tm S) : Prop where
  decl : R P Γ (G e A B) (sort e)
  old : R P Γ T (sort e)
  arg : Repair.Infer P Γ c A
  step : Erasing.One (sh T) (sh (B.inst c))
  strict : ¬ Red (B.inst c) T

theorem Layer.path (d : Layer P e Γ A B c T) : Red T (B.inst c) := by
  have z := d.step.red.ren Nat.pred
  rwa [Thin.lower, Thin.lower] at z

theorem Layer.lost (d : Layer P e Γ A B c T) :
    ¬ R P (G e A B :: Γ) (call c) (arrow e (sh T)) := by
  intro k
  obtain ⟨_, _, eq, _, l⟩ := (topG .refl k).pi_inv
  cases eq
  have j := (l.ren Nat.pred).ren Nat.pred
  apply d.strict
  simpa only [Thin.lower] using j

theorem Layer.build (r : Rules P e) (d : Layer P e Γ A B c T)
    (ok : BelowArrow P Γ e (B.inst c)) :
    R P (H e (sh T) :: G e A B :: Γ) (tag e (call c)) (sort e) := by
  obtain ⟨_, p, y⟩ := d.arg
  obtain ⟨_, _, l, w⟩ := ok
  have g := Has.wk w d.decl
  change R P _ (sh (arrow e _)) _ at g
  rw [shiftArrow] at g
  exact applyTag r (.wk d.old d.decl) (callG d.decl y p) d.step.red (l.ren _) g

theorem Layer.iff (r : Rules P e) (d : Layer P e Γ A B c T) :
    Goal P (G e A B :: Γ) e (sh T) (call c) ↔ BelowArrow P Γ e (B.inst c) :=
  ⟨recover r d.decl, fun h => ⟨_,_,.refl,arrowSort r (d.build r h)⟩⟩

/-- V can reduce to another complete instance over a shorter prefix. -/
inductive Next (P : Spec S) (e : S) :
    List (Tm S) → Tm S → List (Tm S) → Tm S → Prop
  | peel {Γ A B c T V : _} : Layer P e Γ A B c T → Red V (tag e (call c)) →
      Next P e (H e (sh T) :: G e A B :: Γ) V Γ (B.inst c)

theorem smaller (n : Next P e Γ V Δ E) : Γ.length = Δ.length + 2 := by
  cases n; rfl

theorem back (r : Rules P e) (n : Next P e Γ V Δ E) (h : BelowArrow P Δ e E) :
    BelowArrow P Γ e V := by
  cases n with
  | peel d l => exact ⟨_,_,l,arrowSort r (d.build r h)⟩

/-- Allow both the domain and body to move independently, even when
    the term c has no known sorted type. -/
def Simple (P : Spec S) (e : S) (Γ : List (Tm S)) (B c : Tm S) :=
  (∃ Y, Red (B.inst c) Y ∧ BareResult.Bare Y) ∨
  (∃ X Y v, Red B Y ∧ Red c v ∧ Plan P older (X :: Γ) Y (sort e) ∧ Repair.Infer P Γ v X) ∨
  (∃ X Y v, Red B Y ∧ Red c v ∧ R P (X :: Γ) Y (sort e) ∧ R P Γ v X)

theorem close (r : Rules P e) (d : Layer P e Γ A B c T)
    (h : Simple P e Γ B c) : BelowArrow P Γ e (B.inst c) := by
  rcases h with ⟨_, l, b⟩ | ⟨_, _, _, l, j, b, _, p, y⟩ | ⟨_, _, _, l, j, b, y⟩
  · exact bare r d.old d.path l b
  · exact ⟨_,_,(Root.arg _ j).trans (l.sub _),arrowSort r (Repair.exactSort (plug b y p))⟩
  · exact ⟨_,_,(Root.arg _ j).trans (l.sub _),arrowSort r (instantiate b y)⟩

def Last (P : Spec S) (e : S) :=
  ∀ {Γ A B c T}, Layer P e Γ A B c T → ¬ Simple P e Γ B c →
    (∀ Δ E, ¬ Next P e Γ (B.inst c) Δ E) → BelowArrow P Γ e (B.inst c)

theorem descend (r : Rules P e) (h : Last P e) (d : Layer P e Γ A B c T) :
    BelowArrow P Γ e (B.inst c) := by
  generalize eq : Γ.length = m
  induction m using Nat.strongRecOn generalizing Γ A B c T with
  | ind m ih =>
    by_cases b : Simple P e Γ B c
    · exact close r d b
    by_cases n : ∃ Δ E, Next P e Γ (B.inst c) Δ E
    · obtain ⟨Δ, _, n⟩ := n
      apply back r n
      have k : Δ.length < m := by rw [← eq, smaller n]; omega
      cases n with
      | peel j _ => exact ih _ k j rfl
    · exact h d b (fun Δ E m => n ⟨Δ,E,m⟩)

theorem restricted (r : Rules P e) : Test P e ↔ Last P e := by
  constructor
  · intro t Γ A B c T d _ _
    obtain ⟨_, l, y⟩ := d.arg
    exact (d.iff r).mp (t d.decl d.old y l d.step d.strict)
  · intro h Γ A B c L T w t y l p n
    have d : Layer P e Γ A B c T := ⟨w,t,⟨_,l,y⟩,p,n⟩
    exact (d.iff r).mpr (descend r h d)

theorem lastCriterion : (∀ (S : Type u) (P : Spec S), EP P) ↔ Last Ω none :=
  criterion.trans (restricted ContextForce.rules)

end FrontierResearch.CompatibleSubstitutions.Nested
