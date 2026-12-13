import FrontierResearch.Reflection
import FrontierResearch.Universal

namespace FrontierResearch.ProductHead
open Tm Regular Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {W A B X Y T : Tm S} {p : S}

/-- Neither typing requires a specified type. The returned product
    need not refine the one supplied in the input. -/
def Test (P : Spec S) :=
  ∀ {Γ f a T A B}, R P Γ (app f a) T → Red (app f a) (pi A B) →
    ∃ X Y U, Red (app f a) (pi X Y) ∧ R P (X :: Γ) Y U

def Sorted (P : Spec S) :=
  ∀ {Γ f a p A B}, R P Γ (app f a) (sort p) → Red (app f a) (pi A B) →
    ∃ X Y q, Red (app f a) (pi X Y) ∧ R P Γ (pi X Y) (sort q)

theorem input (h : R P Γ W T) (r : Red W (pi A B)) :
    ∃ p, R P Γ W (sort p) := by
  cases view (Subject.reduction (Subject.sound h) r) with
  | prod _ _ _ c =>
    obtain ⟨_, u, v⟩ := c.join
    rw [u.fromSort] at v
    exact ⟨_, .reduce rfl h v⟩

theorem necessary (ep : EP P) : Sorted P := by
  intro Γ f a p A B d r
  obtain ⟨q, k⟩ := Universal.necessary ep d r
  exact ⟨A, B, q, r, k⟩

theorem forget (h : Sorted P) : Test P := by
  intro Γ f a T A B d r
  obtain ⟨_, g⟩ := input d r
  obtain ⟨X, Y, _, v, k⟩ := h g r
  obtain ⟨_, y⟩ := codomain k
  exact ⟨X, Y, _, v, y⟩

theorem previous (h : R P (A :: Γ) B T) : ∃ p, R P Γ A (sort p) := by
  generalize e : A :: Γ = Ξ at h
  induction h with
  | ax => cases e
  | start d | wk _ d => cases e; exact ⟨_, d⟩
  | prod _ _ _ i _ | app _ _ i _ | reduce _ _ _ i => exact i e
  | abs _ _ _ i => exact i e
  | conv bad => cases bad

/-- The sort recovered from R need not be the ordinary sort.
    Erasure is used only to infer the outer shape of the assigned type. -/
theorem someSort (h : R P Γ B T) (d : D P Γ B (sort p)) : ∃ q, R P Γ B (sort q) := by
  have c := unique Reflection.oneSort.1 (Collapse.typing (Subject.sound h)) (Collapse.typing d)
  obtain ⟨_, l, r⟩ := c.join
  rw [Red.fromSort (s := ()) r] at l
  obtain ⟨U, k, e⟩ := Collapse.pull l (m := T) rfl
  cases U with
  | sort => exact ⟨_, .reduce rfl h k⟩
  | _ => cases e

theorem exposure (h : Test P) (w : R P Γ W (sort p)) (r : Red W (pi A B)) :
    ∃ X Y q, Red W (pi X Y) ∧ R P (X :: Γ) Y (sort q) := by
  cases W with
  | app =>
    obtain ⟨X, Y, _, e, t⟩ := h w r
    obtain ⟨_, b⟩ := codomain (Subject.reduction (Subject.sound w) e)
    obtain ⟨_, g⟩ := someSort t b
    exact ⟨_, _, _, e, g⟩
  | pi =>
    obtain ⟨_, d⟩ := codomain w
    exact ⟨_, _, _, .refl, d⟩
  | lam =>
    obtain ⟨_, _, e, _⟩ := Root.fromLam r
    cases e
  | sort => cases r.fromSort
  | var i =>
    have bad : pi A B = var i := r.preserve (Q := fun t => t = var i)
      (by rintro _ _ rfl k; cases k; rfl) rfl
    cases bad

/-- All products reached from an immediate redex lie below the
    contractum, even with earlier reductions in the body or argument. -/
theorem belowRoot {a b} (r : Red (app (lam A b) a) (pi X Y)) :
    Red (b.inst a) (pi X Y) := by
  obtain ⟨_, _, l, t, u⟩ := Root.fromApp r
  rcases u with eq | ⟨_, _, rfl, k⟩
  · cases eq
  obtain ⟨_, _, eq, _, m⟩ := Root.fromLam l
  cases eq
  exact ((m.sub (single a)).trans (Root.arg _ t)).trans k

def Move (P : Spec S) :=
  ∀ {Γ A B X p q s}, R P Γ A (sort p) → R P (A :: Γ) B (sort q) →
    R P Γ X (sort s) → Conv A X → ∃ C t, Red B C ∧ R P (X :: Γ) C (sort t)

private theorem cancel (B : Tm S) : (B.ren (under Nat.succ)).inst (var 0) = B := by
  rw [inst, sub_ren]
  have e : (fun i => single (var 0 : Tm S) (under Nat.succ i)) = var := by
    funext i; cases i <;> rfl
  rw [e, sub_id]

/-- In context x:X test (λz:A.Πd:B.e) x. Any typing of the new
    codomain witnesses the required sorting of its declaration. -/
theorem move (test : Test P) {e : S} (ax : P.ax e e) (rule : ∀ p, P.rule p e e) :
    Move P := by
  intro Γ A B X p q s a b x c
  let L := A.ren Nat.succ
  let D := B.ren (under Nat.succ)
  have d : R P (L :: X :: Γ) D (sort q) := below b x
  have z : R P (L :: X :: Γ) (sort e) (sort e) := (valid d).sorts ax
  have m : R P (L :: X :: Γ) (pi D (sort e)) (sort e) := .prod d (.wk z d) (rule q)
  have v : R P (X :: Γ) (pi L (sort e)) (sort e) := .prod (.wk a x) z (rule p)
  obtain ⟨_, l, r⟩ := c.join
  have k : R P (X :: Γ) (app (lam L (pi D (sort e))) (var 0)) (sort e) :=
    .app (B := sort e) (.reduce rfl (.abs m v) (.pi (l.ren Nat.succ) .refl))
      (.reduce rfl (.start x) (r.ren Nat.succ))
  have u : Red (app (lam L (pi D (sort e))) (var 0)) (pi B (sort e)) := by
    have t := Red.beta (A := L) (b := pi D (sort e)) (a := var 0)
    change Red _ (pi (D.inst (var 0)) (sort e)) at t
    rwa [show D.inst (var 0) = B from cancel B] at t
  obtain ⟨_, _, _, y, h⟩ := test k u
  have g := belowRoot y
  change Red (pi (D.inst (var 0)) (sort e)) _ at g
  rw [show D.inst (var 0) = B from cancel B] at g
  obtain ⟨_, _, eq, r, _⟩ := g.pi_inv
  cases eq
  obtain ⟨_, w⟩ := previous h
  exact ⟨_, _, r, w⟩

end FrontierResearch.ProductHead
