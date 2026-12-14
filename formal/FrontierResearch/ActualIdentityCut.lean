import FrontierResearch.ActualIdentityCriterion

namespace FrontierResearch.ActualIdentity
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open Erasing (One)
universe u
variable {S : Type u} {e p : S} {T U m A f g : Tm S} {i : Nat} {b a : Tm S} {n : Nat}
  {F G : Tm S → Prop}

/-- The unique redex is a normal lambda on a variable. Only a
    function spine with normal arguments and product codomains intervene. -/
inductive Cut : Tm S → Tm S → Prop where
  | root {A b : Tm S} {i : Nat} : NF A → NF b →
      Cut (app (lam A b) (var i)) (b.inst (var i))
  | left {f g a : Tm S} : Cut f g → NF a → Cut (app f a) (app g a)
  | right {A b a : Tm S} : NF A → Cut b a → Cut (pi A b) (pi A a)

theorem Cut.one (h : Cut m T) : One m T := by
  induction h with
  | root => exact .beta
  | left _ _ i => exact .funPos i
  | right _ _ i => exact .cod i

theorem Cut.nonLam (h : Cut m T) : NonLam m := by
  cases h <;> intro _ _ e <;> cases e

theorem noStep (n : NF m) (u : One m T) : False := by
  induction n generalizing T with
  | var | sort => cases u
  | pi _ _ i j =>
    cases u with
    | dom h => exact i h
    | cod h => exact j h
  | lam _ _ i j =>
    cases u with
    | ann h => exact i h
    | body h => exact j h
  | app _ _ a i j =>
    cases u with
    | beta => exact a rfl
    | funPos h => exact i h
    | arg h => exact j h

theorem Cut.unique (h : Cut m T) (u : One m U) : U = T := by
  induction h generalizing U with
  | root a b =>
    cases u with
    | beta => rfl
    | funPos g => exact (noStep (.lam a b) g).elim
    | arg g => cases g
  | left x n j =>
    cases u with
    | beta => exact (x.nonLam rfl).elim
    | funPos g => rw [j g]
    | arg g => exact (noStep n g).elim
  | right n _ j =>
    cases u with
    | dom g => exact (noStep n g).elim
    | cod g => rw [j g]

theorem Cut.ren (h : Cut m T) (ρ : Nat → Nat) : Cut (m.ren ρ) (T.ren ρ) := by
  induction h generalizing ρ with
  | root a b => rw [ren_inst]; exact .root (a.ren _) (b.ren _)
  | left _ x j => exact .left (j _) (x.ren _)
  | right x _ j => exact .right (x.ren _) (j _)

inductive Route (F : Tm S → Prop) : Nat → Tm S → Tm S → Prop where
  | done {m : Tm S} : F m → NF m → Route F 0 m m
  | step {n : Nat} {m a b : Tm S} : F m → Cut m a → Route F n a b → Route F (n+1) m b

theorem Route.first (j : Route F n m b) : F m := by
  cases j with
  | done h _ | step h _ _ => exact h

theorem Route.after (j : Route F n m b) (u : One m a) : ∃ k, n = k + 1 ∧ Route F k a b := by
  cases j with
  | done _ x => exact (noStep x u).elim
  | step _ h i => exact ⟨_, rfl, (h.unique u).symm ▸ i⟩

theorem Route.all (j : Route F n m b) (h : Red m a) : F a := by
  have i : ∃ k, Route F k a b := by
    apply Erasing.iterate (G := fun t => ∃ k, Route F k t b) _ h ⟨_, j⟩
    rintro _ _ p ⟨_, u⟩
    obtain ⟨_, _, v⟩ := u.after p
    exact ⟨_, v⟩
  obtain ⟨_, t⟩ := i
  exact t.first

end FrontierResearch.ActualIdentity
