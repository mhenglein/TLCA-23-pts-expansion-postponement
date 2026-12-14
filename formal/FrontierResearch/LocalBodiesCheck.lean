import FrontierResearch.LocalBodies

namespace FrontierResearch.LocalBodies
open Tm Regular Uniqueness FinitePlan RequestSupport
universe u
variable {S : Type u}

/-- Read a variable's declaration and follow product codomains. There is
    no typing premise for the arguments and no choice of product rules. -/
inductive Trace (Γ : List (Tm S)) : Tm S → Tm S → Prop
  | head {i T} : Lookup Γ i T → Trace Γ (var i) T
  | arg {f a T A B} : Trace Γ f T → Red T (pi A B) → Trace Γ (app f a) (B.inst a)

section
variable {P : Spec S} {Γ Δ : List (Tm S)}
  {m A B T U a b f C : Tm S} {k n lo i : Nat} {p q t : S}

theorem Trace.agree (r : Trace Γ m T) (d : R P Γ m C) : Conv T C := by
  induction r generalizing C with
  | head l => exact .red (Pair.varInv d l)
  | @arg f a T A B _ z ih =>
    obtain ⟨_, _, u, _, t'⟩ := Pair.appInv d
    have c := piParts ((Conv.red z).symm.trans (ih u))
    exact (convSub c.2 (single a)).trans (.red t')

end

/-- The Boolean flag means that the term is also used immediately as a
    lambda body. The recursive premises may branch over infinitely many
    raw reducts. Only well-founded derivations count. -/
inductive Check : List (Tm S) → Nat → Bool → Tm S → Prop
  | var {Γ k i} : Check Γ k false (Tm.var i)
  | sort {Γ k u s} : Check Γ k u (Tm.sort s)
  | pi {Γ k u A b} : Check Γ k false A → Check (A :: Γ) (k+1) false b →
      Check Γ k u (Tm.pi A b)
  | app {Γ k f a} : Check Γ k false f → Check Γ k false a →
      Check Γ k false (Tm.app f a)
  | lam {Γ k A b} : Check Γ k false A → Check (A :: Γ) (k+1) true b →
      Check Γ k false (Tm.lam A b)
  | external {Γ k m} : Check Γ k false m → Call k m → Check Γ k true m
  | trace {Γ k m T} (u : Check Γ k false m) (w : Trace Γ m T)
      (pick : Tm S → Tm S) (below : ∀ V, Red T V → Red V (pick V))
      (next : ∀ V, Red T V → Check Γ k false (pick V)) : Check Γ k true m
  | nested {Γ k A b} (a : ∀ X, Red A X → Check Γ k false X)
      (body : ∀ X, Red A X → Check (X :: Γ) (k+1) true b) : Check Γ k true (Tm.lam A b)

variable {P : Spec S} {Γ Δ : List (Tm S)}
  {m A B T U a b f C : Tm S} {k n lo i : Nat} {p q t : S}

theorem traceBody (w : Trace Γ m T) (pick : Tm S → Tm S)
    (below : ∀ V, Red T V → Red V (pick V))
    (next : ∀ V, Red T V → Solves P Γ (pick V)) : Returns P Γ m := by
  intro Δ A p q t C _ _ _ h d
  obtain ⟨V, r, u⟩ := (w.agree h).join
  have z := u.trans (below V r)
  exact ⟨_, z, Repair.exactSort (next V r (valid h) (Subject.reduction d z))⟩

/-- Keep the ordinary assignment while reducing the subject's annotation.
    Invert the new lambda. Its codomain need only be convertible to B. -/
theorem inside (h : R P Γ (lam A b) (pi T B)) (r : Red A T)
    (d : D P (T :: Γ) B (sort q)) : D P (T :: Γ) b B := by
  cases view (Subject.reduction (Subject.sound h) (.lam r .refl)) with
  | abs body _ c => exact .conv rfl body d (piParts c).2

theorem nestedBody
    (a : ∀ X, Red A X → Solves P Γ X)
    (body : ∀ X, Red A X → Solves P (X :: Γ) b ∧ Returns P (X :: Γ) b) :
    Returns P Γ (lam A b) := by
  intro Δ U p q t C _ _ _ h d
  obtain ⟨_, _, r, _, _⟩ := Repair.generation h
  obtain ⟨X, B, rfl, g, _⟩ := r.pi_inv
  cases view d with
  | prod x y rule c =>
    cases sortEq c
    have v := valid h
    have ax := Repair.exactSort (a X g v x)
    obtain ⟨_, z, j⟩ := (body X g).1 (v.extend ax) (inside h g y)
    obtain ⟨_, s, w⟩ := (body X g).2 rfl ax rule j (Subject.reduction y z)
    exact ⟨_, .pi .refl (z.trans s), .prod ax w rule⟩

theorem sound {u : Bool} (l : Least P lo n) (e : AtPrefix lo n k Γ)
    (h : Check Γ k u m) : Solves P Γ m ∧ (u = true → Returns P Γ m) := by
  induction h with
  | var => exact ⟨variableTerm, by simp⟩
  | sort => exact ⟨sortTerm, fun _ => literalBody trivial⟩
  | pi _ _ i j => exact ⟨productTerm (i e).1 (j e.next).1, fun _ => literalBody trivial⟩
  | app _ _ i j => exact ⟨appTerm (i e).1 (j e).1, by simp⟩
  | lam _ _ i j => exact ⟨lamTerm (i e).1 (j e.next).1 ((j e.next).2 rfl), by simp⟩
  | external _ c i => exact ⟨(i e).1, fun _ => call l e c⟩
  | trace _ w pick z _ i j =>
    exact ⟨(i e).1, fun _ => traceBody w pick z (fun V r => (j V r e).1)⟩
  | nested _ _ i j =>
    exact ⟨lamTerm (i _ .refl e).1 (j _ .refl e.next).1 ((j _ .refl e.next).2 rfl),
      fun _ => nestedBody (fun X r => (i X r e).1)
        (fun X r => ⟨(j X r e.next).1, (j X r e.next).2 rfl⟩)⟩

theorem arbitrary (bad : ¬ EP P) (lo : Nat) :
    ∃ x k, Cone (Miss P) x ∧ lo < x.ctx.length ∧ k ≤ x.ctx.length ∧ Old k x.term ∧
      ∀ ⦃v⦄, Red x.term v → ¬ Check x.ctx k false v :=
  exclude (fun Γ k m => Check Γ k false m) (fun l e h => (sound l e h).1) bad

end FrontierResearch.LocalBodies
