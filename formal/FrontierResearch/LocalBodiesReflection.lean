import FrontierResearch.LocalBodies
import FrontierResearch.SortArgumentSize

namespace FrontierResearch.LocalBodies
open Tm Regular Uniqueness FinitePlan RequestSupport
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m A B T U a b f C : Tm S} {k n lo i : Nat} {p q t : S}

open SortArgument (nonApp)
open Collapse (erase Reflects)

/-- Only immediate application bodies need an external call. The check
    still recurses into arguments, annotations and product domains. -/
def Pass (k : Nat) : Tm S → Prop
  | var _ | sort _ => True
  | app f a => Pass k f ∧ Pass k a
  | pi A b => Pass k A ∧ Pass (k+1) b
  | lam A b => Pass k A ∧ Pass (k+1) b ∧ (nonApp b ∨ Call (k+1) b)

theorem reflectLam (c : Reflects P) (i : Solves P Γ A) (j : Solves P (A :: Γ) b)
    (h : nonApp b) : Solves P Γ (lam A b) := by
  intro T v d
  cases view d with
  | abs y form _ =>
    obtain ⟨_, x⟩ := domain form
    have a := Repair.exactSort (i v x)
    obtain ⟨_, _, u⟩ := j (v.extend a) y
    have g : nonApp (erase b) := by cases b <;> exact h
    obtain ⟨_, z, w⟩ := SortArgument.sorted g (Collapse.typing u)
    have e : R Delay.P (Γ.map erase) (erase (lam A b)) _ :=
      .abs z (.prod (Collapse.typing a) w (show Delay.P.rule () () () from trivial))
    obtain ⟨_, k', q, _⟩ := c d e
    exact adjust ⟨_, .refl, k'⟩ q

theorem solvePass (c : Reflects P) (l : Least P lo n) (e : AtPrefix lo n k Γ)
    (h : Pass k m) : Solves P Γ m := by
  induction m generalizing Γ k with
  | var => exact variableTerm
  | sort => exact sortTerm
  | pi _ _ i j => exact productTerm (i e h.1) (j e.next h.2)
  | app _ _ i j => exact appTerm (i e h.1) (j e h.2)
  | lam _ _ i j =>
    rcases h with ⟨x, y, g | a⟩
    · exact reflectLam c (i e x) (j e.next y) g
    · exact lamTerm (i e x) (j e.next y) (call l e.next a)

theorem persistent (c : Reflects P) (bad : ¬ EP P) (lo : Nat) :
    ∃ x k, Cone (Miss P) x ∧ lo < x.ctx.length ∧ k ≤ x.ctx.length ∧ Old k x.term ∧
      ∀ ⦃v⦄, Red x.term v → ¬ Pass k v :=
  exclude (fun _ k m => Pass k m) (fun l e h => solvePass c l e h) bad

theorem reforming (c : Reforms P) (bad : ¬ EP P) (lo : Nat) :
    ∃ x k, Cone (Miss P) x ∧ lo < x.ctx.length ∧ k ≤ x.ctx.length ∧ Old k x.term ∧
      ∀ ⦃v⦄, Red x.term v → ¬ Pass k v :=
  persistent (Reflection.reflection c) bad lo

end FrontierResearch.LocalBodies
