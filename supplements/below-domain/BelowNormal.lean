import BelowPrefix

namespace FrontierResearch.BelowDomain
open Tm Regular Uniqueness SortPaths DomainLists
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m n f a A B C T U V W X Y : Tm S} {p q s t i j : S} {k : Nat}

theorem subSpine (h : Spine m k) (σ : Nat → Tm S) : Spine (m.sub σ) k := by
  induction h generalizing σ with
  | base => exact .base
  | prod => exact .prod
  | intro _ ih => exact .intro (ih _)
  | call _ ih => exact .call (ih _)

theorem redSpine (h : Spine m k) (r : Red m n) : Spine n k := by
  induction r generalizing k with
  | refl => exact h
  | trans _ _ i j => exact j (i h)
  | beta =>
    cases h with
    | call f => cases f with | intro b => exact subSpine b _
  | pi => cases h; exact .prod
  | lam _ _ _ i => cases h with | intro b => exact .intro (i b)
  | app _ _ i _ => cases h with | call f => exact .call (i f)

theorem literalLambda (h : Spine m (k + 1)) (n : NF m) : ∃ A b, m = lam A b := by
  induction n generalizing k with
  | lam => exact ⟨_, _, rfl⟩
  | app _ _ no ih _ =>
    cases h with
    | call f =>
      obtain ⟨_, _, eq⟩ := ih f
      exact (no eq).elim
  | _ => cases h

theorem normalPrefix (h : Spine m k) (n : NF m) (r : R P Γ m T) : Prefix P Γ m k := by
  induction k generalizing m Γ T with
  | zero => exact .stop
  | succ k ih =>
    obtain ⟨_, _, rfl⟩ := literalLambda h n
    obtain ⟨_, _, _, b, u⟩ := Repair.generation r
    obtain ⟨_, a⟩ := domain u
    cases h with
    | intro d =>
      cases n with
      | lam x y => exact .more .refl x a (ih d y b)

def NormalReturn (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  ∃ n T, Red m n ∧ NF n ∧ R P Γ n T

theorem Blocked.noNormalReturn (h : Blocked P Γ A m B C s i j t) :
    ¬ NormalReturn P (A :: Γ) m := by
  rintro ⟨_, _, r, n, z⟩
  obtain ⟨_, v, _, no, _⟩ := h.forces
  exact no ((normalPrefix (redSpine v r) n z).before r)

/-- Check only the lambda bodies in the paths we can visit. Neither
    the application arguments nor the subject itself have to normalize. -/
def Returns (P : Spec S) : List (Tm S) → Tm S → Prop
  | Γ, lam A b => NormalReturn P (A :: Γ) b ∧ Returns P Γ A ∧ Returns P (A :: Γ) b
  | Γ, pi A B => Returns P Γ A ∧ Returns P (A :: Γ) B
  | Γ, app f _ => Returns P Γ f
  | _, _ => True

theorem Found.excludes (h : Found P Γ m) (r : Returns P Γ m) : False := by
  induction h with
  | atLam z => exact z.noNormalReturn r.1
  | ann _ ih => exact ih r.2.1
  | body _ ih => exact ih r.2.2
  | dom _ ih => exact ih r.1
  | cod _ ih => exact ih r.2
  | fn _ ih => exact ih r

theorem infer (b : Returns P Γ m) (r : R P Γ m T) (d : D P Γ m U) :
    Repair.Infer P Γ m U :=
  Classical.byContradiction (fun no => (locate r d no).excludes b)

theorem returnsNormal (n : NF m) (r : R P Γ m T) : Returns P Γ m := by
  induction n generalizing Γ T with
  | var | sort => exact trivial
  | lam _ y i j =>
    obtain ⟨_, _, _, b, u⟩ := Repair.generation r
    obtain ⟨_, a⟩ := domain u
    exact ⟨⟨_, _, .refl, y, b⟩, i a, j b⟩
  | pi _ _ i j =>
    obtain ⟨_, rfl⟩ := constantTerm r (.inr ⟨_, _, rfl⟩)
    obtain ⟨_, _, a, b, _⟩ := Pair.form r
    exact ⟨i a, j b⟩
  | app _ _ _ i _ =>
    obtain ⟨_, _, f, _⟩ := Pair.appInv r
    exact i f

theorem normal (n : NF m) (r : R P Γ m T) (d : D P Γ m U) : Repair.Infer P Γ m U :=
  infer (returnsNormal n r) r d

end FrontierResearch.BelowDomain
