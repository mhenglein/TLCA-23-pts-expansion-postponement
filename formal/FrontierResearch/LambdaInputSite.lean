import FrontierResearch.LambdaInput

namespace FrontierResearch.LambdaInput
open Tm Regular Uniqueness FinitePlan RequestSupport LocalBodies FailedReturn
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A b B m C T f a : Tm S} {i j k n lo : Nat} {p q t : S} {τ : Nat → Nat}

/-- The indicated application is on the outer spine, not in an argument. -/
inductive Prefix : Tm S → Tm S → Prop
  | here {b : Tm S} : Prefix b b
  | step {b f a : Tm S} : Prefix b f → Prefix b (app f a)

/-- The function has an R-sorted product assignment and the exact input
    is a normal lambda. Instantiation has an R sort, but loses all sorts
    below a reduct. The product itself still has cofinally many sortings. -/
def LossAt (P : Spec S) (Γ : List (Tm S)) (b : Tm S) :=
  ∃ f L c A B s t, Prefix (app f (lam L c)) b ∧ NF (lam L c) ∧
    R P Γ f (pi A B) ∧ R P Γ (lam L c) A ∧
    R P Γ (pi A B) (sort s) ∧ Cofinal P Γ (pi A B) ∧
    R P Γ (B.inst (lam L c)) (sort t) ∧ ¬ Cofinal P Γ (B.inst (lam L c))

theorem LossAt.step (x : LossAt P Γ f) : LossAt P Γ (app f a) := by
  obtain ⟨_, _, _, _, _, _, _, g, r⟩ := x
  exact ⟨_, _, _, _, _, _, _, .step g, r⟩

theorem first (c : Cofinal P Γ (pi A B)) (d : R P Γ f (pi A B))
    (g : R P Γ a A) (nf : NF a) (miss : ¬ Cofinal P Γ (B.inst a)) :
    LossAt P Γ (app f a) := by
  have lamArg : ∃ L u, a = lam L u := Classical.byContradiction fun no =>
    miss (c.apply g nf (by intro L u e; exact no ⟨L, u, e⟩))
  obtain ⟨_, _, rfl⟩ := lamArg
  obtain ⟨_, _, w, y⟩ := c .refl
  obtain ⟨A', B', rfl, l, r⟩ := w.pi_inv
  obtain ⟨_, z⟩ := codomain y
  have arg : R P Γ _ A' := .reduce rfl g l
  have u := Red.pi l r
  exact ⟨_, _, _, _, _, _, _, .here, nf, .reduce rfl d u, arg, y, c.red u,
    instantiate z arg, fun h => miss (h.back (r.sub (single _)))⟩

theorem spine (min' : Least P lo n) (hi : lo < Γ.length) (e : Γ.length = k+n)
    (ok : Clean Γ k τ) (eq : b.ren τ = b) (r : Trace Γ b T)
    (d : R P Γ b C) (nf : NF b) (miss : ¬ Cofinal P Γ C) : LossAt P Γ b := by
  induction r generalizing C with
  | head l => exact False.elim (miss (head min' hi e ok (Tm.var.inj eq) l d))
  | arg _ _ ih =>
    cases nf with
    | app x y _ =>
      obtain ⟨D, E, u, v, w⟩ := Pair.appInv d
      by_cases c : Cofinal P Γ (pi D E)
      · exact first c u v y (fun h => miss (h.red w))
      · exact (ih (Tm.app.inj eq).1 u x c).step

/-- Carry only normality of declarations actually visible in the site. -/
theorem cleanSite (s : Site Γ k m Δ j b) (ok : Clean Γ k τ)
    (eq : m.ren τ = m) (nf : NF m) :
    ∃ ρ, Clean Δ j ρ ∧ b.ren ρ = b := by
  induction s generalizing τ with
  | here =>
    cases nf with
    | lam x _ => exact ⟨_, ok.next x, (Tm.lam.inj eq).2⟩
  | left _ ih => cases nf; exact ih ok (Tm.app.inj eq).1 (by assumption)
  | right _ ih => cases nf; exact ih ok (Tm.app.inj eq).2 (by assumption)
  | piDom _ ih => cases nf; exact ih ok (Tm.pi.inj eq).1 (by assumption)
  | lamDom _ ih => cases nf; exact ih ok (Tm.lam.inj eq).1 (by assumption)
  | piBody _ ih =>
    cases nf with
    | pi x y => exact ih (ok.next x) (Tm.pi.inj eq).2 y
  | lamBody _ ih =>
    cases nf with
    | lam x y => exact ih (ok.next x) (Tm.lam.inj eq).2 y

theorem extract (g : Bad P ⟨Γ, m, p⟩) (nf : NF m) (o : Old k m) :
    ∃ Δ j b C q ρ T, Site Γ k m Δ j b ∧ Failure P Δ b C q ∧
      Clean Δ j ρ ∧ b.ren ρ = b ∧ Trace Δ b T ∧ Red T C := by
  let τ := fun i => if i < k then i+1 else i
  have e : Clean Γ k τ := by
    intro i W h a
    simp [τ, h] at a
  have eq : m.ren τ = m := (o (τ := id) (fun i h => by simp [τ, Nat.not_lt.mpr h])).trans
    (Spines.renId _)
  have z : ¬ SoundAt P Γ k m := by
    obtain ⟨d, v, no⟩ := data g
    exact fun a => no (Repair.exactSort ((infer (domains nf) e eq a).1 v d))
  obtain ⟨Δ, j, b, s, t', y⟩ := locate z
  obtain ⟨_, _, w⟩ := failure y
  obtain ⟨_, clean, eb⟩ := cleanSite s e eq nf
  cases b with
  | var =>
    cases view (Subject.sound w.body) with
    | varAt l _ => exact ⟨_, _, _, _, _, _, _, s, w, clean, eb, .head l, Pair.varInv w.body l⟩
  | app =>
    obtain ⟨_, tr, r⟩ := typedTrace (s.normal nf) w
    exact ⟨_, _, _, _, _, _, _, s, w, clean, eb, tr, r⟩
  | _ => cases t'

end FrontierResearch.LambdaInput
