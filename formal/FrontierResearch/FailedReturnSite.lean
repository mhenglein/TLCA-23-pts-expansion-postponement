import FrontierResearch.FailedReturn

namespace FrontierResearch.FailedReturn
open Tm Regular Uniqueness FinitePlan RequestSupport LocalBodies
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A b B m C T f a : Tm S} {i j k n lo : Nat} {p q t : S} {τ : Nat → Nat}

/-- A literal immediate body of a lambda in the subject, with its actual
    full context and the number of declarations outside the prefix. -/
inductive Site : List (Tm S) → Nat → Tm S → List (Tm S) → Nat → Tm S → Prop
  | here {G u L c} : Site G u (lam L c) (L :: G) (u+1) c
  | left {G u v Z d g x} : Site G u g Z v d → Site G u (app g x) Z v d
  | right {G u v Z d g x} : Site G u x Z v d → Site G u (app g x) Z v d
  | piDom {G u v Z d L c} : Site G u L Z v d → Site G u (pi L c) Z v d
  | piBody {G u v Z d L c} : Site (L :: G) (u+1) c Z v d → Site G u (pi L c) Z v d
  | lamDom {G u v Z d L c} : Site G u L Z v d → Site G u (lam L c) Z v d
  | lamBody {G u v Z d L c} : Site (L :: G) (u+1) c Z v d → Site G u (lam L c) Z v d

theorem Site.depth (e : Site Γ k m Δ j b) :
    Γ.length < Δ.length ∧ Δ.length + k = Γ.length + j := by
  induction e <;> (try simp only [List.length_cons] at *) <;> omega

theorem Site.normal (e : Site Γ k m Δ j b) (h : NF m) : NF b := by
  induction e with
  | here => cases h; assumption
  | _ => cases h; solve_by_elim

theorem locate (g : ¬ SoundAt P Γ k m) :
    ∃ Δ j b, Site Γ k m Δ j b ∧ Test j b ∧ ¬ Returns P Δ b := by
  induction m generalizing Γ k with
  | var | sort => exact False.elim (g trivial)
  | app f a l r =>
    by_cases h : SoundAt P Γ k f
    · obtain ⟨_, _, _, z, v⟩ := r (fun y => g ⟨h, y⟩)
      exact ⟨_, _, _, .right z, v⟩
    · obtain ⟨_, _, _, z, v⟩ := l h
      exact ⟨_, _, _, .left z, v⟩
  | pi A b l r =>
    by_cases h : SoundAt P Γ k A
    · obtain ⟨_, _, _, z, v⟩ := r (k := k+1) (Γ := A :: Γ) (fun y => g ⟨h, y⟩)
      exact ⟨_, _, _, .piBody z, v⟩
    · obtain ⟨_, _, _, z, v⟩ := l h
      exact ⟨_, _, _, .piDom z, v⟩
  | lam A b l r =>
    by_cases h : SoundAt P Γ k A
    · by_cases u : SoundAt P (A :: Γ) (k+1) b
      · refine ⟨_, _, _, .here, ?_, fun y => g ⟨h, u, fun _ => y⟩⟩
        exact Classical.byContradiction fun z => g ⟨h, u, fun t' => (z t').elim⟩
      · obtain ⟨_, _, _, z, v⟩ := r u
        exact ⟨_, _, _, .lamBody z, v⟩
    · obtain ⟨_, _, _, z, v⟩ := l h
      exact ⟨_, _, _, .lamDom z, v⟩

/-- In contrast to an arbitrary witness for Miss, the same b and same
    domain and rule work below the whole assignment. -/
structure Failure (P : Spec S) (Γ : List (Tm S)) (b C : Tm S) (q : S) : Prop where
  binder : ∃ Δ A p t, Γ = A :: Δ ∧ R P Δ A (sort p) ∧ P.rule p q t
  body : R P Γ b C
  sorted : D P Γ C (sort q)
  blocked : ∀ ⦃U⦄, Red C U → ¬ R P Γ U (sort q)

theorem failure (h : ¬ Returns P Γ b) : ∃ C q, Failure P Γ b C q := by
  apply Classical.byContradiction
  intro no
  apply h
  intro Δ A p q t C e a r y d
  exact Classical.byContradiction fun none =>
    no ⟨C, q, ⟨Δ, A, p, t, e, a, r⟩, y, d, fun V z g => none ⟨V, z, g⟩⟩

theorem Failure.reduce (h : Failure P Γ b C q) (r : Red C T) : Failure P Γ b T q :=
  ⟨h.binder, .reduce rfl h.body r, Subject.reduction h.sorted r,
    fun _ z => h.blocked (r.trans z)⟩

theorem Failure.cone (h : Failure P Γ b C q) : Cone (Miss P) ⟨Γ, C, q⟩ := by
  intro U r
  have u := h.reduce r
  obtain ⟨Δ, A, p, t, e, a, w⟩ := h.binder
  exact ⟨u.sorted, ⟨Δ, A, p, t, b, e, a, w, u.body⟩, u.blocked .refl⟩

theorem Failure.follow (h : Failure P Γ b C q) (w : Trace Γ b T) (r : Red T m) :
    ∃ U, Red m U ∧ Red C U ∧ Failure P Γ b U q := by
  obtain ⟨_, l, z⟩ := ((Conv.red r).symm.trans (w.agree h.body)).join
  exact ⟨_, l, z, h.reduce z⟩

theorem extract (g : Miss P ⟨Γ, m, p⟩) (u : Domains m) (o : Old k m) :
    ∃ Δ j b C q, Site Γ k m Δ j b ∧ Test j b ∧ Failure P Δ b C q := by
  let τ := fun i => if i < k then i+1 else i
  have e : Clean Γ k τ := by
    intro i W h a
    simp [τ, h] at a
  have eq : m.ren τ = m := (o (τ := id) (fun i h => by simp [τ, Nat.not_lt.mpr h])).trans
    (Spines.renId _)
  have z : ¬ SoundAt P Γ k m := by
    obtain ⟨d, ⟨_, _, _, _, _, _, _, _, y⟩, no⟩ := g
    exact fun a => no (Repair.exactSort ((infer u e eq a).1 (valid y) d))
  obtain ⟨_, _, _, s, t', y⟩ := locate z
  obtain ⟨_, _, w⟩ := failure y
  exact ⟨_, _, _, _, _, s, t', w⟩

end FrontierResearch.FailedReturn
