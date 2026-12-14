import EdgeBridge

namespace FrontierResearch.IdentityEdge
open Tm Regular Root Spines Alternating Pivotal
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M : Pool S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {X Y A B T U f d k i m : Tm S} {xs : List (Tm S)}

open ContextStep (sh)
open NormalTelescope (dummy dummySort dummyApply applyConv Plus enrich)

/-- Both the source and the target type have R sorts. The dummy
    argument puts the source and target under the mixed product rules. -/
theorem cast (r : Rules P e) (h : R P Γ m X) (x : R P Γ X (sort s))
    (y : R P Γ Y (sort t)) (c : Conv X Y) :
    ∃ n, R P Γ n Y ∧ Red n m := by
  have b := (valid h).sorts r.ax
  have j : R P Γ (lam (sort e) (sh m)) (dummy e X) := .abs (.wk h b) (dummySort r x)
  have z := dummySort r y
  have q := dummyApply (.start z) r
  have w : R P Γ (lam (dummy e Y) (app (var 0) (sort e))) (pi (dummy e Y) (sh Y)) :=
    .abs q (.prod z (.wk y z) (r.left _))
  have k : Conv (dummy e X) (dummy e Y) := by
    obtain ⟨_, l, u⟩ := c.join
    exact .trans (.red (.pi .refl (l.ren _))) (.symm (.red (.pi .refl (u.ren _))))
  have d := applyConv w j k
  rw [inst_ren_succ] at d
  refine ⟨_, d, .trans .beta ?_⟩
  change Red (app (lam (sort e) (sh m)) (sort e)) m
  exact .trans .beta (by rw [inst_ren_succ]; exact .refl)

/-- Target assignments reduce to the old declarations. Only the
    target context needs R validity. -/
inductive Mirror (P : Spec S) : List (Tm S) → List (Tm S) → Prop where
  | nil : Mirror P [] []
  | cons {Γ Δ : List (Tm S)} {X A : Tm S} {s : S} :
      Mirror P Γ Δ → R P Δ X (sort s) → Red X A → Mirror P (A :: Γ) (X :: Δ)

theorem sameContext (v : Valid P .only Γ) : Mirror P Γ Γ := by
  induction Γ with
  | nil => exact .nil
  | cons _ _ ih =>
    obtain ⟨_, d⟩ := ProductHead.previous (v.vars .zero)
    exact .cons (ih (valid d)) d .refl

def Above (P : Spec S) (Δ : List (Tm S)) (m T : Tm S) :=
  ∃ n X, Red n m ∧ Red X T ∧ R P Δ n X ∧
    ((∃ s, R P Δ X (sort s)) ∨ ∃ s, X = sort s)

theorem Above.atSort (h : Above P Γ m (sort s)) :
    ∃ n, R P Γ n (sort s) ∧ Red n m := by
  obtain ⟨n, _, d, p, g, _⟩ := h
  exact ⟨n, .reduce rfl g p, d⟩

theorem Above.target (r : Rules P e) (h : Above P Γ m T) (y : R P Γ Y (sort s))
    (c : Conv T Y) : ∃ n, R P Γ n Y ∧ Red n m := by
  obtain ⟨n, X, d, p, g, u⟩ := h
  have v := (Conv.red p).trans c
  have q : ∃ t, R P Γ X (sort t) := by
    rcases u with a | ⟨t, rfl⟩
    · exact a
    obtain ⟨_, i, j⟩ := v.join
    cases i.fromSort
    obtain ⟨_, a⟩ := NormalTelescope.hasAxiom (Subject.reduction (Subject.sound y) j)
    exact ⟨_, (valid g).sorts a⟩
  obtain ⟨_, x⟩ := q
  obtain ⟨_, z, b⟩ := cast r g x y v
  exact ⟨_, z, b.trans d⟩

/-- Ordinary typing admits an R-typed expansion of both subject and type.
    The enlarged subject must be allowed to contain new redexes. -/
theorem expandPlus (r : Rules P e) (h : Plus P Γ m T) (d : Mirror P Γ Δ) :
    Above P Δ m T := by
  induction h generalizing Δ with
  | ax a =>
    cases d
    exact ⟨_, _, .refl, .refl, .ax a, .inr ⟨_, rfl⟩⟩
  | start =>
    cases d with
    | cons _ x l =>
      exact ⟨_, _, .refl, l.ren _, .start x, .inl ⟨_, .wk x x⟩⟩
  | wk _ _ ih _ =>
    cases d with
    | cons b x _ =>
      obtain ⟨_, _, z, p, w, q⟩ := ih b
      refine ⟨_, _, z.ren _, p.ren _, .wk w x, ?_⟩
      rcases q with ⟨_, a⟩ | ⟨_, rfl⟩
      · exact .inl ⟨_, .wk a x⟩
      · exact .inr ⟨_, rfl⟩
  | prod _ _ rule i j =>
    obtain ⟨_, x, p⟩ := (i d).atSort
    obtain ⟨_, y, q⟩ := (j (.cons d x p)).atSort
    exact ⟨_, _, .pi p q, .refl, .prod x y rule, .inr ⟨_, rfl⟩⟩
  | abs _ _ rule _ i j k =>
    obtain ⟨_, x, p⟩ := (i d).atSort
    obtain ⟨_, y, q⟩ := (j (.cons d x p)).atSort
    obtain ⟨_, z, b⟩ := (k (.cons d x p)).target r y (.symm (.red q))
    have a := Has.prod x y rule
    exact ⟨_, _, .lam p b, .pi p q, .abs z a, .inl ⟨_, a⟩⟩
  | app _ _ rule _ _ i j k l =>
    obtain ⟨_, x, p⟩ := (i d).atSort
    obtain ⟨_, y, q⟩ := (j (.cons d x p)).atSort
    obtain ⟨_, u, b⟩ := (k d).target r (.prod x y rule) (.symm (.red (.pi p q)))
    obtain ⟨_, w, t⟩ := (l d).target r x (.symm (.red p))
    exact ⟨_, _, .app b t, .trans (q.sub (Tm.single _)) (Root.arg _ t),
      .app u w, .inl ⟨_, instantiate y w⟩⟩
  | conv _ _ c i j =>
    obtain ⟨_, x, p⟩ := (j d).atSort
    obtain ⟨_, y, b⟩ := (i d).target r x (c.trans (.symm (.red p)))
    exact ⟨_, _, b, p, y, .inl ⟨_, x⟩⟩

theorem expandSort (r : Rules P e) (v : Valid P .only Γ) (a : D P Γ T (sort s)) :
    ∃ X, R P Γ X (sort s) ∧ Red X T :=
  (expandPlus r (enrich a) (sameContext v)).atSort

end FrontierResearch.IdentityEdge
