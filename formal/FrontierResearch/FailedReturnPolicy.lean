import FrontierResearch.FailedReturnChain

namespace FrontierResearch.FailedReturn
open Tm Regular Uniqueness FinitePlan RequestSupport LocalBodies
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A b B m C T f a : Tm S} {i j k n lo : Nat} {p q t : S} {τ : Nat → Nat}

variable {x y : Node S}

/-- The choice may depend on the current request, actual call and
    assignment. It specifies a trace endpoint T and any reduct V of T. -/
abbrev Choice (S : Type u) :=
  Node S → List (Tm S) → Tm S → Tm S → S → Tm S → Tm S → Prop

def Admissible (P : Spec S) (choose : Choice S) :=
  ∀ (x : Node S) ⦃Δ f a C q⦄, NF (app f a) → Failure P Δ (app f a) C q →
    ∃ T V, Trace Δ (app f a) T ∧ Red T V ∧ choose x Δ (app f a) C q T V

/-- In particular one can require the chosen trace to expose the actual
    assignment by a last reduction, and choose that assignment. -/
theorem actual : Admissible P (fun _ _ _ C _ _ V => V = C) := by
  intro _ _ _ _ _ _ h w
  obtain ⟨_, z, u⟩ := typedTrace h w
  exact ⟨_, _, z, u, rfl⟩

def Pause (P : Spec S) (x : Node S) :=
  ∃ Δ j b i q, Segment P x.ctx 0 x.term Δ j b i ∧ i ≤ x.ctx.length ∧
    Cone (Miss P) ⟨Δ, b, q⟩ ∧ NoNormal b

def Link (P : Spec S) (choose : Choice S) (x y : Node S) :=
  ∃ Δ j b i q u f a C T V, Segment P x.ctx 0 x.term Δ j b i ∧ i ≤ x.ctx.length ∧
    Cone (Miss P) ⟨Δ, b, q⟩ ∧ Applied P Δ j b y.ctx u f a C y.level ∧
    Trace y.ctx (app f a) T ∧ Red T V ∧ choose x y.ctx (app f a) C y.level T V ∧
    Red V y.term ∧ Red C y.term

variable {choose : Choice S}

theorem Link.progress (z : Link P choose x y) :
    x.ctx.length < y.ctx.length ∧ Cone (Miss P) y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, seg, _, _, w, _, _, _, _, d⟩ := z
  exact ⟨Nat.lt_of_le_of_lt seg.length.1 w.deep, (w.2.2.reduce d).cone⟩

theorem next (policy : Admissible P choose) (c : Cone (Miss P) x) :
    Pause P x ∨ ∃ y, Link P choose x y := by
  obtain ⟨Δ, j, b, i, q, seg, bound, g, _, _, out⟩ :=
    advance (Γ := x.ctx) (m := x.term) (p := x.level) (n := x.ctx.length) c (oldZero _) (by omega)
  rcases out with no | ⟨Z, u, f, a, C, s, w⟩
  · exact .inl ⟨_, _, _, _, _, seg, bound, g, no⟩
  obtain ⟨_, _, nf, site⟩ := w.1
  obtain ⟨T, V, t', d, ok⟩ := policy x (site.normal nf) w.2.2
  obtain ⟨U, v, r, _⟩ := w.traces.2 t' d
  exact .inr ⟨⟨Z, U, s⟩, Δ, j, b, i, q, u, f, a, C, T, V, seg, bound, g, w, t', d, ok, v, r⟩

inductive Reaches (P : Spec S) (choose : Choice S) (x : Node S) : Node S → Prop
  | start : Reaches P choose x x
  | step {a b : Node S} : Reaches P choose x a → Link P choose a b → Reaches P choose x b

theorem Reaches.keep (z : Reaches P choose x y) (c : Cone (Miss P) x) :
    x.ctx.length ≤ y.ctx.length ∧ Cone (Miss P) y := by
  induction z with
  | start => exact ⟨Nat.le_refl _, c⟩
  | step _ d ih => exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt d.progress.1), d.progress.2⟩

/-- A path need not stop at a request with no normal form. If no such
    stop is reachable, dependent choice supplies infinitely many links. -/
theorem alternative (policy : Admissible P choose) (c : Cone (Miss P) x) :
    (∃ y, Reaches P choose x y ∧ Pause P y) ∨
    ∃ path : Nat → Node S, path 0 = x ∧ ∀ i, Link P choose (path i) (path (i+1)) := by
  by_cases h : ∃ y, Reaches P choose x y ∧ Pause P y
  · exact .inl h
  let A := {y // Reaches P choose x y}
  have step : ∀ y : A, ∃ z : A, Link P choose y.val z.val := by
    intro y
    rcases next policy (y.property.keep c).2 with a | ⟨z, u⟩
    · exact False.elim (h ⟨_, y.property, a⟩)
    · exact ⟨⟨z, .step y.property u⟩, u⟩
  let seq : Nat → A := Nat.rec (motive := fun _ => A) ⟨x, .start⟩
    (fun _ y => Classical.choose (step y))
  exact .inr ⟨fun i => (seq i).val, rfl, fun i => Classical.choose_spec (step (seq i))⟩

theorem necessary (bad : ¬ EP P) (lo : Nat) :
    ∃ x, Cone (Miss P) x ∧ lo < x.ctx.length ∧
      ∀ choose, Admissible P choose →
        (∃ y, Reaches P choose x y ∧ Pause P y) ∨
        ∃ path : Nat → Node S, path 0 = x ∧ ∀ i, Link P choose (path i) (path (i+1)) := by
  obtain ⟨x, c, g⟩ := unbounded (seeded bad) lo
  exact ⟨x, c, g, fun _ h => alternative h c⟩

end FrontierResearch.FailedReturn
