import FrontierResearch.FreshAppliedLink

namespace FrontierResearch.FreshApplied
open Tm Regular
open Uniqueness (view)
open ContextStep (sh)
open SupplyReturn (Raised)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z : List (Tm S)} {e p q r s t : S}
  {A B X Y T U V f g b a d m n w : Tm S} {ρ : Nat → Nat} {j k l : Nat} {F : Tm S → Prop}

/-- A sort recovered by cutting is either the original or the fresh one. -/
def Form (P : Spec S) (e : S) (Γ : List (Tm S)) (m : Tm S) (p : S) :=
  ∃ q, R P Γ m (sort q) ∧ (q = p ∨ q = e)

theorem Form.product (w : Fresh P e) (x : Form P e Γ A p) (y : Form P e (A :: Γ) B q)
    (g : P.rule p q r) : Form P e Γ (pi A B) r := by
  obtain ⟨_, a, h⟩ := x
  obtain ⟨_, b, t⟩ := y
  rcases h with rfl | rfl
  · rcases t with rfl | rfl
    · exact ⟨_, .prod a b g, .inl rfl⟩
    exact ⟨_, .prod a b (w.rule _), .inr rfl⟩
  exact ⟨_, .prod a b (w.left _), .inr rfl⟩

def Carries (P : Spec S) (e : S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∀ {Z Δ ρ F n U}, Link P e Γ Z Δ ρ F → Trim e F (m.ren ρ) n → D P Δ n U →
    ∃ V, Trim e F (T.ren ρ) V ∧ R P Δ n V

theorem Carries.form (f : Carries P e Γ m (sort p)) (l : Link P e Γ Z Δ ρ F)
    (v : Trim e F (m.ren ρ) n) (d : D P Δ n (sort q)) : Form P e Δ n p := by
  obtain ⟨_, t, k⟩ := f l v d
  cases t with
  | sort => exact ⟨_, k, .inl rfl⟩
  | cut => exact ⟨_, k, .inr rfl⟩
  | tree =>
    obtain ⟨_, _, r, _⟩ := SortPaths.commonDomain (Subject.sound k) d
    cases r.fromSort
  | wrap w => exact (noFun (l.typed w)).elim

theorem Carries.wk (f : Carries P e Γ m T) : Carries P e (A :: Γ) (sh m) (sh T) := by
  intro Z Δ ρ F n U l v d
  unfold sh at v ⊢
  rw [ren_ren] at v ⊢
  exact f l.drop v d

/-- The new input and output may each have some ordinary sort.
    Do not assume their product can already be formed. -/
def Domain (P : Spec S) (e : S) (Γ : List (Tm S)) (m : Tm S) :=
  ∀ {Z Δ ρ F A B X s}, Link P e Γ Z Δ ρ F → m.ren ρ = pi A B →
    Trim e F A X → D P Δ X (sort s) →
    (∃ p, R P Δ X (sort p)) ∧
    ∀ {Y q}, Trim e (Raised F) B Y → D P (X :: Δ) Y (sort q) →
      ∃ t, R P Δ (pi X Y) (sort t)

theorem Domain.wk (h : Domain P e Γ m) : Domain P e (X :: Γ) (sh m) := by
  intro Z Δ ρ F A B Y s l g
  rw [sh, ren_ren] at g
  exact h l.drop g

theorem components (x : R P Γ A (sort p)) (j : P.rule p q r)
    (a : Carries P e Γ A (sort p)) (b : Carries P e (A :: Γ) B (sort q)) :
    Domain P e Γ (pi A B) := by
  intro Z Δ ρ F D E X s l g u d
  cases g
  have h := Carries.form a l u d
  obtain ⟨_, k, a₀⟩ := h
  refine ⟨⟨_, k⟩, ?_⟩
  intro Y t v f
  have y := Carries.form b (l.up x k u) v f
  obtain ⟨_, m, _⟩ := Form.product l.fresh ⟨_, k, a₀⟩ y j
  exact ⟨_, m⟩

/-- If the new assignment is a literal sort, regularity alone need
    not sort it. An unchanged sort inherits the source axiom. -/
theorem typedAssignment (w : Fresh P e) (v : Trim e F (B.ren ρ) V)
    (old : R P (A :: Γ) B (sort p)) (x : R P (X :: Δ) m V) :
    ∃ q, D P (X :: Δ) V (sort q) := by
  rcases regular (Subject.sound x) with ⟨_, rfl⟩ | k
  · generalize eq : B.ren ρ = u at v
    cases v with
    | cut => exact ⟨_, (valid (Subject.sound x)).sorts w.ax⟩
    | sort =>
      cases B <;> cases eq
      cases view (Subject.sound old) with
      | ax a _ => exact ⟨_, (valid (Subject.sound x)).sorts a⟩
  exact k

end FrontierResearch.FreshApplied
