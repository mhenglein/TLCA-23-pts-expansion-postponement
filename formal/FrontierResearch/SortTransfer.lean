import FrontierResearch.SortPaths
import FrontierResearch.Companion
import FrontierResearch.Reflection

namespace FrontierResearch.SortTransfer
open Tm Regular Uniqueness SortPaths
universe u
variable {S : Type u} {P : Spec S} {k : Mode} {Γ : List (Tm S)}
  {A B X Y m n T : Tm S} {p q s : S}

/-- Propagate a selected obstruction through product premises.
    The other premise is required to have a jointly possible pair. -/
inductive Route (P : Spec S) (start : S → S → Prop) : S → S → Prop
  | base {p q : S} : start p q → Route P start p q
  | left {a b c d p q : S} : p ≠ q → P.rule a b p → P.rule c d q →
      Route P start a c → Joint P b d → Route P start p q
  | right {a b c d p q : S} : p ≠ q → P.rule a b p → P.rule c d q →
      Joint P a c → Route P start b d → Route P start p q

/-- A specific application lacks the new sort, though a reduct has it in D. -/
def Miss (P : Spec S) (k : Mode) (p q : S) :=
  ∃ Γ f a u, Has P k Γ (app f a) (sort p) ∧ Red (app f a) u ∧
    D P Γ u (sort q) ∧ ¬ Has P k Γ (app f a) (sort q)

def Start (P : Spec S) (p q : S) := p ≠ q ∧ Active P p ∧ Joint P p q

/-- Transfer from q to p is needed only when a product accepts q on the right. -/
def Accepts (P : Spec S) (start : S → S → Prop) :=
  ∀ {p q s t}, Route P start p q → P.rule s q t → ∃ u, P.rule s p u

def Safe (P : Spec S) := Accepts P (Start P)

private theorem ordinary (h : Has P k Γ m T) : D P Γ m T := by
  cases k
  · exact h
  · exact Subject.sound h

private theorem form (d : Has P k Γ (pi A B) (sort p)) :
    ∃ a b, Has P k Γ A (sort a) ∧ Has P k (A :: Γ) B (sort b) ∧ P.rule a b p := by
  cases k with
  | only => exact Pair.form d
  | ordinary =>
    cases view d with
    | prod x y r c =>
      cases sortEq c
      exact ⟨_, _, x, y, r⟩

/-- The reduct's codomain is typed under X. Restore the original domain A.
    The variable assigned A may be used at X by ordinary conversion. -/
private theorem restore (a : D P Γ A (sort p)) (x : D P Γ X (sort s)) (r : Red A X)
    (b : D P (X :: Γ) Y (sort q)) : D P (A :: Γ) Y (sort q) := by
  have v : MapTo P .ordinary (X :: Γ) (A :: Γ) var := by
    refine ⟨(valid a).extend a, ?_⟩
    intro i U l
    rw [sub_id]
    cases l with
    | zero => exact .conv rfl (.start a) (.wk x a) (.red (r.ren _))
    | succ g => exact .wk ((valid a).vars g) a
  simpa only [sub_id] using transport b v

private theorem varRed {i} (h : Red (var i) n) : n = var i := by
  exact h.preserve (Q := fun m => m = var i) (by rintro _ _ rfl s; cases s; rfl) rfl

/-- Descent is on the original term. The reduct can be arbitrarily large. -/
theorem trace (d : Has P k Γ m (sort p)) (r : Red m n) (e : D P Γ n (sort q))
    (bad : ¬ Has P k Γ m (sort q)) : Route P (Miss P k) p q := by
  induction m generalizing Γ n p q with
  | var i =>
    cases varRed r
    cases view (ordinary d) with
    | varAt a l =>
      cases view e with
      | varAt b t =>
        cases lookupEq a b
        cases sortEq (l.symm.trans t)
        exact False.elim (bad d)
  | sort a =>
    cases r.fromSort
    cases view e with
    | ax h t =>
      cases sortEq t
      exact False.elim (bad ((valid d).sorts h))
  | lam => exact False.elim (noLambda (ordinary d))
  | app f a => exact .base ⟨_, _, _, _, d, r, e, bad⟩
  | pi A B i j =>
    have ne : p ≠ q := fun h => bad (h ▸ d)
    obtain ⟨X, Y, rfl, l, t⟩ := r.pi_inv
    obtain ⟨a, b, ha, hb, u⟩ := form d
    obtain ⟨c, v, hx, hy, w⟩ := form e
    have g := restore (ordinary ha) hx l hy
    by_cases good : Has P k Γ A (sort c)
    · have no : ¬ Has P k (A :: Γ) B (sort v) := fun h => bad (.prod good h w)
      exact .right ne u w (joint (ordinary ha) hx (.red l))
        (j hb t g no)
    · exact .left ne u w (i ha l hx good)
        (joint (ordinary hb) g (.red t))

theorem toRules (r : Route P (Miss P k) p q) : Route P (Start P) p q := by
  induction r with
  | base h =>
    obtain ⟨_, _, _, _, d, l, e, bad⟩ := h
    exact .base ⟨fun eq => bad (eq ▸ d), active (ordinary d), joint (ordinary d) e (.red l)⟩
  | left n a b _ h i => exact .left n a b i h
  | right n a b h _ i => exact .right n a b h i

theorem accepts (safe : Safe P) (k : Mode) : Accepts P (Miss P k) :=
  fun r h => safe (toRules r) h

theorem replace (safe : Accepts P (Miss P k)) (d : Has P k Γ m (sort p))
    (e : D P Γ n (sort q)) (c : Conv m n) {t} (rule : P.rule s q t) :
    ∃ v w, Has P k Γ m (sort v) ∧ P.rule s v w := by
  by_cases good : Has P k Γ m (sort q)
  · exact ⟨_, _, good, rule⟩
  obtain ⟨_, l, r⟩ := c.join
  obtain ⟨_, u⟩ := safe (trace d l (Subject.reduction e r) good) rule
  exact ⟨_, _, d, u⟩

theorem reforms (h : Accepts P (Miss P .ordinary)) : Reforms P := by
  intro Γ A B b E s dp db c
  obtain ⟨_, _, a, g, r⟩ := form dp
  rcases regular db with ⟨u, rfl⟩ | ⟨_, w⟩
  · obtain ⟨_, l, k⟩ := c.join
    rw [l.fromSort] at k
    exact ⟨_, .prod a (Subject.reduction g k) r⟩
  obtain ⟨_, _, y, z⟩ := replace h w g c r
  exact ⟨_, .prod a y z⟩

theorem fit (h : Accepts P (Miss P .only)) : Companion.Fit P := by
  intro Γ b U V p q s t _ w d c rule
  obtain ⟨_, _, y, z⟩ := replace h w (Subject.sound d) c.symm rule
  exact ⟨_, _, _, .refl, y, z⟩

theorem reflect (h : Safe P) : Collapse.Reflects P :=
  Reflection.reflection (reforms (accepts h .ordinary))

theorem oneSort (h : Safe P) (ep : EP Delay.P) : EP P :=
  Collapse.transfer (reflect h) ep

theorem pair (h : Safe P) : EP P ↔ Pair.Test P :=
  ⟨Pair.necessary, fun g => Companion.sufficient g (fit (accepts h .only))⟩

theorem functional (h : Functional P) : Safe P := by
  have eq : ∀ {a b}, Joint P a b → a = b := by
    intro a b j
    induction j with
    | diag => rfl
    | ax x y => exact h.ax x y
    | prod r u _ _ i l => cases i; cases l; exact h.rule r u
  have empty : ∀ {a b}, Route P (Start P) a b → False := by
    intro a b r
    induction r with
    | base x => exact x.1 (eq x.2.2)
    | left _ _ _ _ _ i | right _ _ _ _ _ i => exact i
  intro p q s t r _
  exact False.elim (empty r)

theorem total (h : Products P) : Safe P := fun _ _ => h _ _

/-- A counterexample left over after the one-sort case would need
    an actual failure in D, on a path to a missing product rule. -/
theorem obstruction (ep : EP Delay.P) (bad : ¬ EP P) :
    ∃ p q s t, Route P (Miss P .ordinary) p q ∧ P.rule s q t ∧ ¬ ∃ u, P.rule s p u := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply Collapse.transfer _ ep
  apply Reflection.reflection
  apply reforms
  intro p q s t r w
  apply Classical.byContradiction
  intro none
  exact no ⟨p, q, s, t, r, w, none⟩

end FrontierResearch.SortTransfer
