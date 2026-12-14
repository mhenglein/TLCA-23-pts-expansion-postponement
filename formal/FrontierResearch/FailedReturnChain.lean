import FrontierResearch.FailedReturnApplied

namespace FrontierResearch.FailedReturn
open Tm Regular Uniqueness FinitePlan RequestSupport LocalBodies
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A b B m C T f a : Tm S} {i j k n lo : Nat} {p q t : S} {τ : Nat → Nat}

variable {x y : Node S}

/-- An external return. We keep both the actual inferred assignment
    and the smaller reduct chosen using its older dependencies. -/
def External (P : Spec S) (Γ : List (Tm S)) (k : Nat) (m : Tm S)
    (Δ : List (Tm S)) (j : Nat) (U : Tm S) (q : S) :=
  ∃ v b C, Red m v ∧ NF v ∧ Site Γ k v Δ j b ∧ Test j b ∧ Call j b ∧
    Failure P Δ b C q ∧ Red C U ∧ Old (j+1) U

theorem External.short (h : External P Γ k m Δ j T q) :
    Γ.length < Δ.length ∧ j < Δ.length ∧ Δ.length + k = Γ.length + j ∧
      Cone (Miss P) ⟨Δ, T, q⟩ ∧ Old (j+1) T := by
  obtain ⟨_, _, _, _, _, s, _, c, w, r, o⟩ := h
  obtain ⟨_, plan, _⟩ := escape (meetsMiss P) w.body
  exact ⟨s.depth.1, (result plan c).1, s.depth.2, (w.reduce r).cone, o⟩

/-- One segment contains only external calls. The final index is their
    number. Note the change from suffix length j to j+1 in the tail. -/
inductive Segment (P : Spec S) :
    List (Tm S) → Nat → Tm S → List (Tm S) → Nat → Tm S → Nat → Prop
  | stop {G u g} : Segment P G u g G u g 0
  | more {G u g Z z V s W w d l} : External P G u g Z z V s →
      Segment P Z (z+1) V W w d l → Segment P G u g W w d (l+1)

theorem Segment.length (h : Segment P Γ k m Δ j b i) :
    Γ.length ≤ Δ.length ∧ Δ.length + k + i = Γ.length + j := by
  induction h with
  | stop => exact ⟨Nat.le_refl _, rfl⟩
  | more x _ ih =>
    obtain ⟨_, _, _, _, _⟩ := x.short
    omega

def NoNormal (m : Tm S) := ∀ ⦃v⦄, Red m v → ¬ NF v

/-- Either a segment ends in a persistent term without a normal form,
    or the next step is a genuine application outside the prefix test. -/
def Exit (P : Spec S) (Γ : List (Tm S)) (k : Nat) (m : Tm S) :=
  ∃ Δ j b i q, Segment P Γ k m Δ j b i ∧ i ≤ Γ.length - k ∧
    Cone (Miss P) ⟨Δ, b, q⟩ ∧ j ≤ Δ.length ∧ Old j b ∧
    (NoNormal b ∨ ∃ Z u f a C s, Applied P Δ j b Z u f a C s)

theorem advance (g : Cone (Miss P) ⟨Γ, m, p⟩) (o : Old k m) (e : Γ.length = k+n) :
    Exit P Γ k m := by
  induction n using Nat.strongRecOn generalizing Γ m k p with
  | ind n ih =>
    by_cases h : ∃ v, Red m v ∧ NF v
    · obtain ⟨v, r, nf⟩ := h
      obtain ⟨Δ, j, b, C, q, s, z, w⟩ :=
        extract (Γ := Γ) (m := v) (p := p) (g r) (domains nf) (o.red r)
      by_cases c : Call j b
      · obtain ⟨_, plan, _⟩ := escape (meetsMiss P) w.body
        obtain ⟨_, U, d, a'⟩ := result plan c
        have step : External P Γ k m Δ j U q := ⟨v, b, C, r, nf, s, z, c, w, d, a'⟩
        obtain ⟨_, lt, len, cone, old⟩ := step.short
        obtain ⟨_, _, _, _, _, tail, bound, rest⟩ :=
          ih (n-1) (by omega) cone old (by omega)
        exact ⟨_, _, _, _, _, .more step tail, by omega, rest⟩
      · refine ⟨Γ, k, m, 0, p, .stop, by omega, g, by omega, o, .inr ?_⟩
        cases b with
        | var => exact False.elim (c (.head z))
        | app => exact ⟨_, _, _, _, _, _, ⟨v, r, nf, s⟩, c, w⟩
        | _ => cases z
    · exact ⟨Γ, k, m, 0, p, .stop, by omega, g, by omega, o,
        .inl fun _ r nf => h ⟨_, r, nf⟩⟩

theorem restart (h : Applied P Γ k m Δ j f a C q) (w : Trace Δ (app f a) T)
    (r : Red T b) :
    ∃ U, Red b U ∧ Red C U ∧ Cone (Miss P) ⟨Δ, U, q⟩ ∧ Exit P Δ 0 U := by
  obtain ⟨U, s, z, y⟩ := h.traces.2 w r
  exact ⟨U, s, z, y.cone, advance (n := Δ.length) y.cone (oldZero _) (by omega)⟩

end FrontierResearch.FailedReturn
