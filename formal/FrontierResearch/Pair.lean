import FrontierResearch.Uniqueness

namespace FrontierResearch.Pair
open Tm Regular Uniqueness Subject Repair
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {A B U W X T m a f : Tm S} {p q s : S}

/-- The two newest declarations use only the same prefix Γ.
    There is no constraint relating the output to the input type. -/
def Test (P : Spec S) : Prop :=
  ∀ {Γ W U T p q}, R P Γ W (sort p) → R P Γ U (sort q) →
    R P (W.ren Nat.succ :: U :: Γ) (app (var 0) (var 1)) T →
    ∃ C s, R P (W.ren Nat.succ :: U :: Γ) (app (var 0) (var 1)) C ∧
      R P (W.ren Nat.succ :: U :: Γ) C (sort s)

theorem varInv {i : Nat} (h : R P Γ (var i) T) (v : Lookup Γ i A) : Red A T := by
  generalize e : var i = m at h
  induction h generalizing i A with
  | start => cases e; cases v; exact .refl
  | reduce _ _ r ih => exact (ih v e).trans r
  | @wk _ m _ _ _ _ _ ih _ =>
    cases m with
    | var j =>
      change var i = var (j+1) at e
      cases e
      cases v with
      | succ l => exact (ih l rfl).ren _
    | _ => cases e
  | conv bad => cases bad
  | _ => cases e

theorem appInv (h : R P Γ (app f a) T) :
    ∃ L Y, R P Γ f (pi L Y) ∧ R P Γ a L ∧ Red (Y.inst a) T := by
  generalize e : app f a = m at h
  induction h generalizing f a with
  | app x y => cases e; exact ⟨_, _, x, y, .refl⟩
  | reduce _ _ r ih =>
    obtain ⟨_, _, x, y, d⟩ := ih e
    exact ⟨_, _, x, y, d.trans r⟩
  | @wk _ m _ _ _ _ z ih _ =>
    cases m with
    | app =>
      change app _ _ = app _ _ at e
      cases e
      obtain ⟨_, _, x, y, d⟩ := ih rfl
      have r := d.ren Nat.succ
      rw [ren_inst] at r
      exact ⟨_, _, .wk x z, .wk y z, r⟩
    | _ => cases e
  | conv bad => cases bad
  | _ => cases e

theorem form (h : R P Γ (pi A B) (sort s)) :
    ∃ p q, R P Γ A (sort p) ∧ R P (A :: Γ) B (sort q) ∧ P.rule p q s := by
  suffices ∀ {m T}, R P Γ m T → ∀ {A B}, m = pi A B →
      ∃ p q u, T = sort u ∧ R P Γ A (sort p) ∧ R P (A :: Γ) B (sort q) ∧ P.rule p q u by
    obtain ⟨_, _, _, e, w⟩ := this h rfl
    cases e; exact ⟨_, _, w⟩
  clear h
  intro m T g
  induction g with
  | prod a b r => intro _ _ e; cases e; exact ⟨_, _, _, rfl, a, b, r⟩
  | @wk _ m _ _ _ _ hx i _ =>
    intro _ _ e
    cases m with
    | pi =>
      change pi _ _ = pi _ _ at e
      cases e
      obtain ⟨_, _, _, rfl, k, j, r⟩ := i rfl
      exact ⟨_, _, _, rfl, .wk k hx, below j hx, r⟩
    | _ => cases e
  | reduce _ _ r i =>
    intro _ _ e
    obtain ⟨_, _, _, rfl, w⟩ := i e
    exact ⟨_, _, _, r.fromSort, w⟩
  | conv bad => cases bad
  | _ => intro _ _ e; cases e

/-- A type assigned to an application always has an ordinary sorting,
    even in a system with terminal sorts. -/
theorem appSort (h : R P Γ (app f a) T) : ∃ s, D P Γ T (sort s) := by
  obtain ⟨_, _, g, k, r⟩ := appInv h
  rcases regular (sound g) with ⟨_, b⟩ | ⟨_, w⟩
  · cases b
  obtain ⟨_, d⟩ := codomain w
  exact ⟨_, Subject.reduction (instantiate d (sound k)) r⟩

theorem necessary (ep : EP P) : Test P := by
  intro Γ W U T p q _ _ h
  obtain ⟨s, t⟩ := appSort h
  exact ⟨T, s, h, exactSort (drop (ep _ _ _ t))⟩

/-- All types of a fixed variable-headed call are convertible.
    The specification need not be functional. -/
theorem agree {i : Nat} (g : R P Γ (app (var i) a) T)
    (h : R P Γ (app (var i) a) U) : Conv T U := by
  obtain ⟨_, _, f₁, _, r₁⟩ := appInv g
  obtain ⟨_, _, f₂, _, r₂⟩ := appInv h
  cases view (sound f₁) with
  | varAt d p =>
    cases view (sound f₂) with
    | varAt e q =>
      cases lookupEq d e
      exact (Conv.red r₁).symm.trans
        ((convSub (piParts (p.symm.trans q)).2 (single a)).trans (.red r₂))

private def twice (m : Tm S) := (m.ren Nat.succ).ren Nat.succ

/-- Eliminate the two independent variables with the given function and argument. -/
private theorem project (test : Test P) (w : R P Γ W (sort p)) (u : R P Γ U (sort q))
    (g : R P Γ f W) (h : R P Γ a U) (d : Red W (pi A B)) (e : Red U A) :
    ∃ C s, R P Γ (app f a) C ∧ R P Γ C (sort s) ∧ Conv (B.inst a) C := by
  let Δ := W.ren Nat.succ :: U :: Γ
  have f₀ : R P Δ (var 0) (twice W) := .start (.wk w u)
  have x₀ : R P Δ (var 1) (twice U) := .wk (.start u) (.wk w u)
  let L := B.ren (under Nat.succ) |>.ren (under Nat.succ)
  have y : R P Δ (app (var 0) (var 1)) (L.inst (var 1)) :=
    .app (.reduce rfl f₀ ((d.ren Nat.succ).ren Nat.succ))
      (.reduce rfl x₀ ((e.ren Nat.succ).ren Nat.succ))
  obtain ⟨C, s, k, l⟩ := test w u y
  have t := instantiate (instantiate k (.wk g u)) h
  have b := instantiate (instantiate l (.wk g u)) h
  have c := convSub (convSub (agree y k) (single (f.ren Nat.succ))) (single a)
  have r : ((L.inst (var 1)).inst (f.ren Nat.succ)).inst a = B.inst a := by
    simp only [inst, sub_sub, L, sub_ren]
    apply congrArg (fun σ => B.sub σ)
    funext i
    cases i <;> rfl
  change Conv (((L.inst (var 1)).inst (f.ren Nat.succ)).inst a) _ at c
  rw [r] at c
  change R P Γ (app ((f.ren Nat.succ).inst a) a) _ at t
  rw [inst_ren_succ] at t
  exact ⟨_, s, t, b, c⟩

theorem application (test : Test P) (w : R P Γ W (sort p)) (u : R P Γ U (sort q))
    (g : R P Γ f W) (h : R P Γ a U) (d : Conv (pi A B) W) (e : Conv A U) :
    ∃ C s, R P Γ (app f a) C ∧ R P Γ C (sort s) ∧ Conv (B.inst a) C := by
  obtain ⟨_, l, r⟩ := d.join
  obtain ⟨_, _, rfl, a₁, b₁⟩ := l.pi_inv
  obtain ⟨_, a₂, u₂⟩ := ((Conv.red a₁).symm.trans e).join
  obtain ⟨C, s, k, z, c⟩ := project test w u g h (r.trans (.pi a₂ .refl)) u₂
  exact ⟨C, s, k, z, (Conv.red (b₁.sub (single a))).trans c⟩

end FrontierResearch.Pair
