import FrontierResearch.Rules

namespace FrontierResearch.Repair
open Tm
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {m A : Tm S}

/-- Output before any final expansion. -/
def Infer (P : Spec S) (Γ : List (Tm S)) (m A : Tm S) :=
  ∃ C, Red A C ∧ R P Γ m C

def Everywhere (P : Spec S) := ∀ Γ m A, D P Γ m A → Infer P Γ m A

/-- One shared codomain, possibly different from the one returned by inference.
    No uniform choice function is required. -/
def Match (P : Spec S) :=
  ∀ Γ A b B C s, D P (A :: Γ) b B → D P Γ (pi A B) (sort s) →
    R P (A :: Γ) b C → Red B C → R P Γ (pi A B) (sort s) →
    ∃ E t, Conv B E ∧ R P (A :: Γ) b E ∧ R P Γ (pi A E) (sort t)

theorem drop (h : Final P Γ m A) : Infer P Γ m A := by
  rcases h with h | ⟨B, _, hb, _, r⟩
  · exact ⟨_, .refl, h⟩
  · exact ⟨B, r, hb⟩

theorem exactSort {s} (h : Infer P Γ m (sort s)) : R P Γ m (sort s) := by
  obtain ⟨_, r, hm⟩ := h
  rwa [r.fromSort] at hm

section
variable (reg : ∀ {Γ m A}, D P Γ m A → (∃ s, A = sort s) ∨ ∃ s, D P Γ A (sort s))
include reg in
theorem finish (h : Everywhere P) : EP P := by
  intro Γ m A d
  rcases reg d with ⟨s, rfl⟩ | ⟨s, ds⟩
  · exact .inl (exactSort (h _ _ _ d))
  · obtain ⟨B, r, hb⟩ := h _ _ _ d
    exact .inr ⟨B, s, hb, exactSort (h _ _ _ ds), r⟩
end

section
variable
  (join : ∀ {a b : Tm S}, Conv a b → ∃ c, Red a c ∧ Red b c)
  (rename : ∀ {a b : Tm S}, Red a b → ∀ ρ, Red (a.ren ρ) (b.ren ρ))
  (substRed : ∀ {a b : Tm S}, Red a b → ∀ σ, Red (a.sub σ) (b.sub σ))
  (inv : ∀ {A B t : Tm S}, Red (pi A B) t → ∃ C D, t = pi C D ∧ Red A C ∧ Red B D)
  (weak : ∀ {A Γ b B X s}, R P (A :: Γ) b B → R P Γ X (sort s) →
    R P (A.ren Nat.succ :: X :: Γ) (b.ren (under Nat.succ)) (B.ren (under Nat.succ)))

include join rename substRed inv in
theorem inferAll (repair : Match P) : Everywhere P := by
  intro Γ m A d
  induction d with
  | ax h => exact ⟨_, .refl, .ax h⟩
  | start _ ih => exact ⟨_, .refl, .start (exactSort ih)⟩
  | wk _ _ im ia =>
    obtain ⟨T, r, ht⟩ := im
    exact ⟨_, rename r Nat.succ, .wk ht (exactSort ia)⟩
  | prod _ _ rule ia ib => exact ⟨_, .refl, .prod (exactSort ia) (exactSort ib) rule⟩
  | abs db dp ib ip =>
    obtain ⟨C, r, hc⟩ := ib
    obtain ⟨E, _, eq, he, hp⟩ := repair _ _ _ _ C _ db dp hc r (exactSort ip)
    obtain ⟨F, bf, ef⟩ := join eq
    exact ⟨_, .pi .refl bf, .reduce rfl (.abs he hp) (.pi .refl ef)⟩
  | @app _ _ a _ _ _ _ iF ia =>
    obtain ⟨_, r, hf⟩ := iF
    obtain ⟨_, _, rfl, dom, cod⟩ := inv r
    obtain ⟨_, arg, ha⟩ := ia
    obtain ⟨_, d1, d2⟩ := join (.trans (.symm (.red dom)) (.red arg))
    exact ⟨_, substRed cod (single a),
      .app (.reduce rfl hf (.pi d1 .refl)) (.reduce rfl ha d2)⟩
  | conv _ _ _ eq ih _ =>
    obtain ⟨_, r, hm⟩ := ih
    obtain ⟨_, a, b⟩ := join (.trans eq.symm (.red r))
    exact ⟨_, a, .reduce rfl hm b⟩
  | reduce e => cases e

include weak rename in
theorem generation {b T} (h : R P Γ (lam A b) T) :
    ∃ E t, Red (pi A E) T ∧ R P (A :: Γ) b E ∧ R P Γ (pi A E) (sort t) := by
  generalize e : lam A b = m at h
  induction h generalizing A b with
  | abs hb hp =>
    cases e
    exact ⟨_, _, .refl, hb, hp⟩
  | reduce _ _ r ih =>
    obtain ⟨E, t, re, he, hp⟩ := ih e
    exact ⟨E, t, .trans re r, he, hp⟩
  | @wk _ m _ _ _ _ hx ih _ =>
    cases m with
    | lam A' b' =>
      change lam A b = lam _ _ at e
      cases e
      obtain ⟨E, t, re, he, hp⟩ := ih rfl
      exact ⟨_, t, rename re Nat.succ, weak he hx, .wk hp hx⟩
    | _ => cases e
  | conv bad => cases bad
  | _ => cases e

include weak rename inv in
theorem necessary (h : EP P) : Match P := by
  intro Γ A b B C s db dp _ _ _
  obtain ⟨T, r, ht⟩ := drop (h _ _ _ (.abs db dp))
  obtain ⟨E, t, re, he, hp⟩ := generation rename weak ht
  obtain ⟨_, _, rfl, _, br⟩ := inv r
  obtain ⟨_, _, e, _, er⟩ := inv re
  cases e
  exact ⟨E, t, .trans (.red br) (.symm (.red er)), he, hp⟩
end

end FrontierResearch.Repair

namespace FrontierResearch.Repair
open Tm
universe u
variable {S : Type u} {P : Spec S}

/-- A local failure must block all choices, including ones outside the cone below C. -/
def Obstruction (P : Spec S) :=
  ∃ Γ A b B C s, D P (A :: Γ) b B ∧ D P Γ (pi A B) (sort s) ∧
    R P (A :: Γ) b C ∧ Red B C ∧ R P Γ (pi A B) (sort s) ∧
    (¬ R P (A :: Γ) b B) ∧
    (∀ F, Red C F → ∀ t, ¬ R P Γ (pi A F) (sort t)) ∧
    (∀ E, Conv B E → R P (A :: Γ) b E → ∀ t, ¬ R P Γ (pi A E) (sort t))

theorem failure_iff : ¬ Match P ↔ Obstruction P := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro none
    apply bad
    intro Γ A b B C s db dp hc r hp
    apply Classical.byContradiction
    intro miss
    apply none
    refine ⟨Γ, A, b, B, C, s, db, dp, hc, r, hp, ?_, ?_, ?_⟩
    · exact fun hb => miss ⟨B, s, .red .refl, hb, hp⟩
    · exact fun F cf t hf =>
        miss ⟨F, t, .red (r.trans cf), .reduce rfl hc cf, hf⟩
    · exact fun E be he t ht => miss ⟨E, t, be, he, ht⟩
  · rintro ⟨Γ, A, b, B, C, s, db, dp, hc, r, hp, _, _, block⟩ repair
    obtain ⟨E, t, be, he, ht⟩ := repair Γ A b B C s db dp hc r hp
    exact block E be he t ht

/-- Sufficient: some product in the cone is formable, with no constraint on its sort. -/
def Cofinal (P : Spec S) :=
  ∀ Γ A B C s, R P Γ (pi A B) (sort s) → Red B C →
    ∃ F t, Red C F ∧ R P Γ (pi A F) (sort t)

theorem ofCofinal (h : Cofinal P) : Match P := by
  intro Γ A b B C s _ _ hc r hp
  obtain ⟨F, t, cf, hf⟩ := h Γ A B C s hp r
  exact ⟨F, t, .red (r.trans cf), .reduce rfl hc cf, hf⟩

end FrontierResearch.Repair
