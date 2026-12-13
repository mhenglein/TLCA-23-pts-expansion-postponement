import FrontierResearch.TreeGap

namespace FrontierResearch.ColourConflict
open Tm Regular Uniqueness TypeChange
universe u
variable {S : Type u} {P : Spec S} {c : S → Bool} {Γ : List (Tm S)}
  {m n T U X Y A B : Tm S} {s t : S}

/-- No condition on axiom pairs. -/
def Alternates (P : Spec S) (c : S → Bool) :=
  ∀ ⦃s t u⦄, P.rule s t u → c s ≠ c u ∧ c t = c u

def Ends (m : Tm S) := ∃ T, Red m T ∧ Tree T

private theorem Ends.pull (h : Ends n) (r : Red m n) : Ends m := by
  obtain ⟨_, q, t⟩ := h
  exact ⟨_, r.trans q, t⟩

private theorem Ends.sub (h : Ends m) (σ : Nat → Tm S) : Ends (m.sub σ) := by
  obtain ⟨_, q, t⟩ := h
  have k := q.sub σ
  rw [t.closed] at k
  exact ⟨_, k, t⟩

/-- Keep the subject when comparing two assignments. At each unmatched
    product prefix the subject can still expose its corresponding lambda. -/
private inductive Shape (c : S → Bool) : Tm S → Tm S → Tm S → Prop where
  | same {m T U : Tm S} : Conv T U → Shape c m T U
  | last {m T U : Tm S} {p q : S} : (c p ≠ c q → Ends m) →
      Conv (sort p) T → Conv (sort q) U → Shape c m T U
  | more {m A b E D T U : Tm S} : Red m (lam A b) → Shape c b E D →
      Conv (pi A E) T → Conv (pi A D) U → Shape c m T U

private theorem Shape.move (h : Shape c n T U) (r : Red m n) (l : Conv T X) (k : Conv U Y) :
    Shape c m X Y := by
  cases h with
  | same q => exact .same (l.symm.trans (q.trans k))
  | last f a b => exact .last (fun e => (f e).pull r) (a.trans l) (b.trans k)
  | more d j a b => exact .more (r.trans d) j (a.trans l) (b.trans k)

private theorem Shape.sub (h : Shape c m T U) (σ : Nat → Tm S) :
    Shape c (m.sub σ) (T.sub σ) (U.sub σ) := by
  induction h generalizing σ with
  | same q => exact .same (convSub q _)
  | last f a b => exact .last (fun e => (f e).sub σ) (convSub a _) (convSub b _)
  | more d _ a b j => exact .more (d.sub σ) (j (lift σ)) (convSub a σ) (convSub b σ)

private theorem apart (q : Conv (sort s) (pi A B)) : False := by
  obtain ⟨_, d, e⟩ := q.join
  obtain ⟨_, _, rfl, _⟩ := e.pi_inv
  cases d.fromSort

private theorem Shape.call (h : Shape c m (pi A B) (pi X Y)) (a : Tm S) :
    Shape c (app m a) (B.inst a) (Y.inst a) := by
  cases h with
  | same q => exact .same (convSub (piParts q).2 (single a))
  | last _ l _ => exact (apart l).elim
  | more d j l r =>
    exact (j.sub (single a)).move ((Red.app d .refl).trans .beta)
      (convSub (piParts l).2 _) (convSub (piParts r).2 _)

private theorem Shape.ends (h : Shape c m (sort s) (sort t)) (ne : c s ≠ c t) : Ends m := by
  cases h with
  | same q => exact (ne (congrArg c (sortEq q))).elim
  | last f a b => cases sortEq a; cases sortEq b; exact f ne
  | more _ _ a _ => exact (apart a.symm).elim

private theorem other {a b x y : Bool} (p : x ≠ a) (q : y ≠ b) (r : a ≠ b) : x ≠ y := by
  intro e
  cases e
  cases x <;> cases a <;> cases b <;> contradiction

private theorem compare (r : Alternates P c) (g : D P Γ m T) (h : D P Γ m U) :
    Shape c m T U := by
  induction m generalizing Γ T U with
  | var =>
    cases view g with
    | varAt a x =>
      cases view h with
      | varAt b y => cases lookupEq a b; exact .same (x.symm.trans y)
  | sort =>
    cases view g with
    | ax _ x =>
      cases view h with
      | ax _ y => exact .last (fun _ => ⟨_, .refl, .leaf⟩) x y
  | pi _ _ i j =>
    cases view g with
    | prod a b p x =>
      cases view h with
      | prod d e q y =>
        refine .last ?_ x y
        intro diff
        obtain ⟨_, k, l⟩ := (i a d).ends (other (r p).1 (r q).1 diff)
        obtain ⟨_, w, t⟩ := (j b e).ends (fun v => diff
          ((r p).2.symm.trans (v.trans (r q).2)))
        exact ⟨_, .pi k w, .node l t⟩
  | lam _ _ _ j =>
    cases view g with
    | abs b _ x =>
      cases view h with
      | abs d _ y => exact .more .refl (j b d) x y
  | app _ a i _ =>
    cases view g with
    | app b _ x =>
      cases view h with
      | app d _ y => exact ((i b d).call a).move .refl x y

/-- Opposite colours force a finite common tree. -/
theorem tree (r : Alternates P c) (g : D P Γ m (sort s)) (h : D P Γ n (sort t))
    (q : Conv m n) (diff : c s ≠ c t) : ∃ T, Red m T ∧ Red n T ∧ Tree T := by
  obtain ⟨_, l, k⟩ := q.join
  obtain ⟨_, p, a⟩ := (compare r (Subject.reduction g l) (Subject.reduction h k)).ends diff
  exact ⟨_, l.trans p, k.trans p, a⟩

end FrontierResearch.ColourConflict
