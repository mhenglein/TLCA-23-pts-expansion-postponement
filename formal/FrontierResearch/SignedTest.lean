import FrontierResearch.SignedRules
import FrontierResearch.Ranks

namespace FrontierResearch.SignedTest
open Tm SignedRules RuleRoute ColourConflict Regular

inductive Three where
  | i | a | b
open Three

def P : Spec Three where
  ax _ _ := True
  rule p q r := (p = a ∧ q = b ∧ r = b) ∨ (p = b ∧ q = a ∧ r = a) ∨
    (p = i ∧ q = a ∧ r = a) ∨ (p = i ∧ q = b ∧ r = b)

def rank : Three → Nat
  | i => 0
  | _ => 1

def colour : Three → Bool
  | b => true
  | _ => false

private theorem ab : P.rule a b b := .inl ⟨rfl,rfl,rfl⟩
private theorem ba : P.rule b a a := .inr (.inl ⟨rfl,rfl,rfl⟩)
private theorem ia : P.rule i a a := .inr (.inr (.inl ⟨rfl,rfl,rfl⟩))
private theorem ib : P.rule i b b := .inr (.inr (.inr ⟨rfl,rfl,rfl⟩))

theorem levels : Ranked P rank colour := by
  rintro _ _ _ (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;>
    simp [rank, colour]

theorem ep : EP P := ranked levels

theorem noStrict : ¬ ∃ r, Ranks.Ordered P r := by
  rintro ⟨r, h⟩
  exact Nat.lt_asymm (h ab).1 (h ba).1

theorem noGlobal : ¬ ∃ c, Alternates P c := by
  rintro ⟨c, h⟩
  have x := (h ab).1
  have y := (h ia).1
  have z := (h ib).1
  generalize c a = u at x y
  generalize c b = v at x z
  generalize c i = w at y z
  cases u <;> cases v <;> cases w <;> contradiction

/-- Under X:i, the product Πz:X.i has both upper sorts. X cannot
    reduce to a tree. -/
def G : Tm Three := pi (var 0) (sort i)

theorem openProduct :
    R P [sort i] G (sort a) ∧ R P [sort i] G (sort b) ∧ ¬ Ends G := by
  have u : R P [] (sort i) (sort i) := .ax trivial
  have v : R P [sort i] (var 0) (sort i) := .start u
  have w (s) : R P [var 0, sort i] (sort i) (sort s) :=
    .wk (.wk (.ax (s := i) (t := s) trivial) u) v
  refine ⟨.prod v (w a) ia, .prod v (w b) ib, ?_⟩
  rintro ⟨_, q, h⟩
  obtain ⟨_, _, rfl, k, _⟩ := q.pi_inv
  have e := k.preserve (Q := fun z => z = var 0) (by rintro _ _ rfl g; cases g; rfl) rfl
  subst_vars
  cases h with
  | node t _ => cases t

/-- A genuine odd loop can also occur in a system satisfying EP.
    Use the usual two-sort specification for simple types. -/
def simple : Spec Bool where
  ax p q := p = false ∧ q = true
  rule p q r := p = false ∧ q = false ∧ r = false

private theorem simpleRule : simple.rule false false false := ⟨rfl,rfl,rfl⟩

theorem odd : ¬ Signed simple := fun h => h false (.dom .nil simpleRule)

theorem simpleCall :
    R simple [var 0, sort false] (app (lam (var 1) (var 0)) (var 0)) (var 1) := by
  have u : R simple [] (sort false) (sort true) := .ax ⟨rfl,rfl⟩
  have v : R simple [sort false] (var 0) (sort false) := .start u
  have d : R simple [var 0, sort false] (var 1) (sort false) := .wk v v
  exact .app (B := var 2) (.abs (.start d) (.prod d (.wk d d) simpleRule)) (.start v)

private theorem inert {Γ : List (Tm Bool)} {m n : Tm Bool} {p : Bool}
    (h : D simple Γ m (sort p)) (r : Red m n) : n = m := by
  induction m generalizing Γ n p with
  | sort => exact r.fromSort
  | var i =>
    exact r.preserve (Q := fun z => z = var i) (by rintro _ _ rfl g; cases g; rfl) rfl
  | lam => exact (SortPaths.noLambda h).elim
  | app =>
    obtain ⟨_, _, _, ax, rule⟩ := SortPaths.active h
    exact (Bool.false_ne_true (rule.2.1.symm.trans ax.2)).elim
  | pi A E i j =>
    obtain ⟨_, _, rfl, l, k⟩ := r.pi_inv
    cases Uniqueness.view h with
    | prod a b _ _ => rw [i a l, j b k]

theorem converseFails : EP simple ∧ ¬ Signed simple := by
  refine ⟨Repair.sufficient ?_, odd⟩
  intro Γ A E X s h r
  obtain ⟨_, g⟩ := codomain (Subject.sound h)
  cases inert g r
  exact ⟨_, _, .refl, h⟩

end FrontierResearch.SignedTest
