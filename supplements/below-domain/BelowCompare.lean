import BelowSupply

namespace FrontierResearch.BelowDomain
open Tm Regular Uniqueness SortPaths DomainLists
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m n f a A B C T U V W X Y : Tm S} {p q s t i j : S} {k : Nat}
open DomainDescent (Good Cover stable fits)
open ResidualCall (Answer Fits SupplyMap supply)
variable {Ξ : List (Tm S)} {σ τ : Nat → Tm S}

/-- A second sort can be reached after every substitution that
    answers the source declarations and preserves Good on this term. -/
def Reach (P : Spec S) (Γ : List (Tm S)) (m : Tm S) (q : S) :=
  ∀ ⦃Δ σ⦄, Map P Γ Δ σ → Good P (m.sub σ) →
    ∃ n, Red (m.sub σ) n ∧ R P Δ n (sort q)

theorem Reach.before (h : Reach P Γ n q) (r : Red m n) : Reach P Γ m q := by
  intro Δ σ e g
  obtain ⟨_, y, z⟩ := h e (g.red (stable P) (r.sub σ))
  exact ⟨_, (r.sub σ).trans y, z⟩

theorem Reach.sub (x : Reach P Γ m q) (u : Map P Γ Δ σ) :
    Reach P Δ (m.sub σ) q := by
  intro Ξ τ v g
  rw [sub_sub] at g ⊢
  exact x (u.comp v) g

theorem product (x : R P Γ A (sort p)) (a : Reach P Γ A i)
    (b : Reach P (A :: Γ) B j) (r : P.rule i j t) :
    Reach P Γ (pi A B) t := by
  intro Δ σ e g
  cases g with
  | pi u v =>
    obtain ⟨_, d, y⟩ := a e u
    obtain ⟨_, k, z⟩ := b (e.under u x d y) v
    exact ⟨_, .pi d k, .prod y z r⟩

/-- Adapt the paired comparison to a genuine R source and a
    reducible answer. Store the R sorting of the exposed annotation. -/
private inductive Shape (P : Spec S) : List (Tm S) → Tm S → Tm S → Tm S → Prop where
  | same {Γ : List (Tm S)} {m T U : Tm S} : Conv T U → Shape P Γ m T U
  | last {Γ : List (Tm S)} {m T U : Tm S} {p q : S} :
      Reach P Γ m q → Conv (sort p) T → Conv (sort q) U → Shape P Γ m T U
  | more {Γ : List (Tm S)} {m A b X Y T U : Tm S} {r : S} :
      Red m (lam A b) → R P Γ A (sort r) → Shape P (A :: Γ) b X Y →
      Conv (pi A X) T → Conv (pi A Y) U → Shape P Γ m T U

private theorem Shape.move (h : Shape P Γ n T U) (r : Red m n) (l : Conv T X)
    (k : Conv U Y) : Shape P Γ m X Y := by
  cases h with
  | same c => exact .same (l.symm.trans (c.trans k))
  | last f a b => exact .last (f.before r) (a.trans l) (b.trans k)
  | more d u i a b => exact .more (r.trans d) u i (a.trans l) (b.trans k)

private theorem Shape.sub (h : Shape P Γ m T U) (e : Map P Γ Δ σ) :
    Shape P Δ (m.sub σ) (T.sub σ) (U.sub σ) := by
  induction h generalizing Δ σ with
  | same q => exact .same (convSub q _)
  | last f a b => exact .last (f.sub e) (convSub a _) (convSub b _)
  | more d u _ l k j =>
    have a := (supply u e.answers).sort
    exact .more (d.sub σ) a (j (e.up a)) (convSub l _) (convSub k _)

private theorem apart (c : Conv (sort p) (pi A B)) : False := by
  obtain ⟨_, h, j⟩ := c.join
  obtain ⟨_, _, rfl, _⟩ := j.pi_inv
  cases h.fromSort

private theorem Shape.call (h : Shape P Γ m (pi A B) (pi X Y)) (w : Good P m)
    (g : R P Γ a A) : Shape P Γ (app m a) (B.inst a) (Y.inst a) := by
  cases h with
  | same q => exact .same (convSub (piParts q).2 _)
  | last _ l _ => exact (apart l).elim
  | more d u j l r =>
    cases w.red (stable P) d with
    | lam _ safe _ =>
      have z := Map.singleArg safe u g (piParts l).1
      exact (j.sub z).move ((Red.app d .refl).trans .beta)
        (convSub (piParts l).2 _) (convSub (piParts r).2 _)

private theorem Shape.stop (h : Shape P Γ m (sort p) (sort q))
    (d : R P Γ m (sort p)) : Reach P Γ m q := by
  cases h with
  | same e =>
    cases sortEq e
    exact fun _ _ v _ => ⟨_, .refl, (supply d v.answers).sort⟩
  | last f x y => cases sortEq y; exact f
  | more _ _ _ a _ => exact (apart a.symm).elim

private theorem compare (g : Good P m) (x : R P Γ m T) (y : D P Γ m U) :
    Shape P Γ m T U := by
  induction g generalizing Γ T U with
  | var =>
    cases view (Subject.sound x) with
    | varAt a c =>
      cases view y with
      | varAt b d => cases lookupEq a b; exact .same (c.symm.trans d)
  | sort =>
    cases view (Subject.sound x) with
    | ax _ c =>
      cases view y with
      | ax r d => exact .last (fun _ _ v _ => ⟨_, .refl, v.answers.valid.sorts r⟩) c d
  | pi _ _ l k =>
    obtain ⟨_, rfl⟩ := constantTerm x (.inr ⟨_, _, rfl⟩)
    obtain ⟨_, _, a, b, _⟩ := Pair.form x
    cases view y with
    | prod e f r d =>
      exact .last (product a ((l a e).stop a) ((k b f).stop b) r) (.red .refl) d
  | lam _ _ _ _ l =>
    obtain ⟨_, _, z, m, w⟩ := Repair.generation x
    obtain ⟨_, a⟩ := domain w
    cases view y with
    | abs h _ r => exact .more .refl a (l m h) (.red z) r
  | app f _ i _ =>
    obtain ⟨_, _, l, a, t⟩ := Pair.appInv x
    cases view y with
    | app h _ r => exact ((i l h).call f a).move .refl (.red t) r

theorem reachable (g : Good P m) (x : R P Γ m (sort p)) (y : D P Γ m (sort q)) :
    ∃ n, Red m n ∧ R P Γ n (sort q) := by
  have h := (compare g x y).stop x (Map.id x)
  rw [sub_id] at h
  exact h g

theorem cofinal (g : Good P m) (x : R P Γ m (sort p)) (y : D P Γ n (sort q))
    (c : Conv m n) (r : Red m V) : ∃ W, Red V W ∧ R P Γ W (sort q) := by
  obtain ⟨_, d, u⟩ := ((Conv.red r).symm.trans c).join
  obtain ⟨_, e, f⟩ := reachable (g.red (stable P) (r.trans d))
    (DomainDescent.keep g x (r.trans d)) (Subject.reduction y u)
  exact ⟨_, d.trans e, f⟩

end FrontierResearch.BelowDomain
