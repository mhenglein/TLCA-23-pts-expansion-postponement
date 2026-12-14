import FrontierResearch.LiteralIdentity

namespace FrontierResearch.LiteralIdentity
open Tm Regular Uniqueness
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q : S}
  {a m n f g A B T U b v : Tm S} {i : Nat}

variable {k : Marks}

def tail (k : Marks) (i : Nat) := k (i+1)

def contexts (e : S) : Marks → List (Tm S) → List (Tm S)
  | _, [] => []
  | k, A :: Γ => erase e (tail k) A :: contexts e (tail k) Γ

def Typed (e : S) (Γ : List (Tm S)) (k : Marks) :=
  ∀ ⦃i⦄, k i = true → Lookup Γ i (F e)

theorem Typed.down (d : Typed e (A :: Γ) k) : Typed e Γ (tail k) := by
  intro i h
  have drop {X} (v : Lookup (A :: Γ) (i+1) X) : Lookup Γ i (X.ren Nat.pred) := by
    cases v with
    | succ y => rw [Thin.lower]; exact y
  exact drop (d (i := i+1) h)

theorem Typed.next (d : Typed e Γ k) : Typed e (A :: Γ) (up k) := by
  rintro (_ | i) h
  · cases h
  · exact .succ (d (i := i) h)

def Available (P : Spec S) (e : S) :=
  ∀ ⦃Γ⦄, Valid P .only Γ → R P Γ (I e) (F e)

theorem identity (h : R P Γ (I e) A) : A = F e ∧ Available P e := by
  obtain ⟨B, _, r, u, v⟩ := Repair.generation h
  have z : Red (sort e) B := Pair.varInv u .zero
  cases z.fromSort
  refine ⟨(NF.pi NF.sort NF.sort).frozen r, ?_⟩
  obtain ⟨_, _, x, y, rule⟩ := Pair.form v
  intro Δ valid'
  cases view (Subject.sound x) with
  | ax ax1 eq1 =>
    cases view (Subject.sound y) with
    | ax ax2 eq2 =>
      cases sortEq eq1
      cases sortEq eq2
      have g := valid'.sorts ax1
      exact .abs (.start g) (.prod g (.wk (valid'.sorts ax2) g) rule)

/-- A marked application returns its argument. For other applications
    reduce the resulting assignment to account for newly supplied marks. -/
theorem typed (z : Available P e) (t : Typed e Γ k) (d : R P Γ m T) :
    R P (contexts e k Γ) (erase e k m) (erase e k T) := by
  induction d generalizing k with
  | ax r => exact .ax r
  | @start Γ A s _ ih =>
    have y := ih t.down
    have eq : (erase e (tail k) A).ren Nat.succ = erase e k (A.ren Nat.succ) :=
      rename e A (fun _ => rfl)
    rw [← eq, erase]
    split
    · rename_i h
      have j : A.ren Nat.succ = F e := lookupEq .zero (t (i := 0) h)
      have a' : A = F e := by rw [← Thin.lower A, j]; rfl
      subst A
      exact z ((valid y).extend y)
    · exact .start y
  | wk _ _ i j =>
    rw [← rename e _ (k := tail k) (l := k) (ρ := Nat.succ) (fun _ => rfl), ← rename e _ (k := tail k) (l := k) (ρ := Nat.succ) (fun _ => rfl)]
    exact .wk (i t.down) (j t.down)
  | prod _ _ r i j => exact .prod (i t) (j t.next) r
  | abs _ _ i j => exact .abs (i t.next) (j t)
  | @app Γ f a A B x _ i j =>
    rw [erase]
    split
    · rename_i h
      obtain ⟨_, rfl, w⟩ := hitVar h
      have eq := (NF.pi NF.sort NF.sort).frozen (Pair.varInv x (t w))
      cases eq
      exact j t
    · exact .reduce rfl (.app (i t) (j t)) (plug e k B a)
  | reduce _ _ r i => exact .reduce rfl (i t) (reduce e k r)
  | conv h => cases h

end FrontierResearch.LiteralIdentity
