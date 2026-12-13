import FrontierResearch.FamilySubst
import FrontierResearch.NeutralCase
import FrontierResearch.SortPaths

namespace FrontierResearch.FamilyRoute
open Tm Regular Uniqueness BareResult SortPaths RuleRoute RuleColour SortWitness
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {T U A B X Y a b : Tm S} {s t : S} {n : Nat}

/-- No application can have any of the reachable sorts as its type. -/
def Inert (P : Spec S) (s : S) := ∀ ⦃t⦄, Reach P s t → ¬ Active P t

theorem bare (d : D P Γ T (sort s)) (h : Inert P s) : Bare T := by
  induction T generalizing Γ s with
  | var => exact .var
  | sort => exact .sort
  | app => exact (h (Reach.refl _ _) (active d)).elim
  | lam => exact (noLambda d).elim
  | pi A B i j =>
    cases view d with
    | prod a b r c =>
      cases sortEq c
      exact .prod (i a (fun _ p => h ((show Reach P _ _ from ⟨_, .dom .nil r⟩).trans p)))
        (j b (fun _ p => h ((show Reach P _ _ from ⟨_, .cod .nil r⟩).trans p)))

private theorem follow (w : ListAt P Γ T U) (v : AtSort P Γ T s) (h : Inert P s) :
    ∃ V, Red U V ∧ Bare V := by
  induction w generalizing s with
  | nil c =>
    obtain ⟨_, k, d⟩ := v
    have q := bare d h
    exact ⟨_, q.down (c.symm.trans k), q⟩
  | arg c g _ i =>
    obtain ⟨_, _, r, _, y⟩ := Barrier.advance v c g
    exact i y (fun _ p => h ((show Reach P _ _ from ⟨_, .cod .nil r⟩).trans p))

theorem inert (v : AtSort P Γ T s) (h : Inert P s) : Stable P n Γ T := by
  intro Δ σ e _ U w
  obtain ⟨_, c, d⟩ := v
  exact follow w ⟨_, convSub c σ, transport d e⟩ h

/-- Along the right edge of these products no new variable is used.
    Domains may themselves be dependent, as long as they contain no lambdas. -/
inductive Arrows : Tm S → Prop
  | leaf {T : Tm S} : Bare T → NoPi T → Arrows T
  | next {A E : Tm S} : Bare A → Arrows E → Arrows (pi A (E.ren Nat.succ))

theorem Arrows.bareTerm (h : Arrows T) : Bare T := by
  induction h with
  | leaf b => exact b
  | next a _ i => exact .prod a (i.rename _)

private theorem ends {ρ : Nat → Nat} (h : Arrows T) (w : ListAt P Δ (T.ren ρ) U) :
    ∃ V, Red U V ∧ Bare V := by
  induction h with
  | @leaf T b k =>
    have z := b.rename ρ
    cases w with
    | nil c => exact ⟨_, z.down c.symm, z⟩
    | arg c =>
      obtain ⟨_, _, e, _⟩ := (z.down c.symm).pi_inv
      cases T with
      | pi => exact (k .refl).elim
      | _ => cases e
  | @next A E b y i =>
    have z := (Arrows.bareTerm (.next b y)).rename ρ
    cases w with
    | nil c => exact ⟨_, z.down c.symm, z⟩
    | @arg _ _ X Y a c d tail =>
      apply i
      apply tail.change
      have p := (piParts (A := A.ren ρ) (B := (E.ren Nat.succ).ren (under ρ)) c).2
      have e : (E.ren Nat.succ).ren (under ρ) = (E.ren ρ).ren Nat.succ := by
        rw [ren_ren, ren_ren]; rfl
      rw [e] at p
      have q : Conv (((E.ren ρ).ren Nat.succ).inst a) (Y.inst a) := convSub p _
      rwa [inst_ren_succ] at q

theorem arrows (h : Arrows T) : Stable P 0 Γ T := by
  intro Δ σ _ k U w
  have e : ∃ ρ : Nat → Nat, σ = fun i => var (ρ i) := by
    let index : Tm S → Nat := fun m => match m with
      | var i => i
      | _ => 0
    refine ⟨fun i => index (σ i), ?_⟩
    funext i
    obtain ⟨j, _, q⟩ := k i (Nat.zero_le i)
    simp only [q]; rfl
  obtain ⟨ρ, rfl⟩ := e
  rw [← ren_as_sub] at w
  exact ends h w

/-- Expose exactly how the family test can fail. -/
def Miss (P : Spec S) (Γ : List (Tm S)) (T : Tm S) :=
  ∃ Δ σ U, MapTo P .ordinary Γ Δ σ ∧ Keeps 0 0 σ ∧ ListAt P Δ (T.sub σ) U ∧
    ∀ V, Red U V → ¬ Bare V

theorem misses : ¬ Stable P 0 Γ T ↔ Miss P Γ T := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    intro Δ σ e k U w
    exact Classical.byContradiction fun g => no ⟨_, _, _, e, k, w, fun _ r b => g ⟨_, r, b⟩⟩
  · rintro ⟨_, _, _, e, k, w, no⟩ h
    obtain ⟨_, r, b⟩ := h e k w
    exact no _ r b

/-- Stability gives a common declaration even when the assignment X
    has no known R sorting. Neither the argument nor the body reduces. -/
theorem meeting (p : Stable P 0 Γ A) (c : Conv A X)
    (d : R P (A :: Γ) b B) (g : R P Γ a X) :
    ∃ Y U, Red A Y ∧ Red X Y ∧ Bare Y ∧ Red B U ∧ R P (Y :: Γ) b U ∧ R P Γ a Y := by
  obtain ⟨_, h⟩ := ProductHead.previous d
  obtain ⟨_, r, q⟩ := p.here (valid (Subject.sound h))
  have x := q.down (c.symm.trans (.red r))
  have y := q.restore (valid h) (Subject.reduction (Subject.sound h) r)
  obtain ⟨_, v, z⟩ := FamilySubst.move p (.red r) d y
  exact ⟨_, _, r, x, q, v, z, .reduce rfl g x⟩

/-- This explains the old non-meeting assumption. It does not further
    reduce the set of inputs already required to be apart. -/
theorem obstructs {v w : Tm S} (apart : ChangeDomain.Apart P Γ b a)
    (r : Red b w) (q : Red a v) (d : R P (A :: Γ) w B) (g : R P Γ v X)
    (c : Conv A X) : Miss P Γ A := by
  apply misses.mp
  intro p
  obtain ⟨_, _, _, _, _, _, k, h⟩ := meeting p c d g
  exact ChangeDomain.apartIff.mp apart _ _ _ _ r q k h

/-- The nonproduct test is unchanged. In the product test require
    one result whose every reduct still contains an abstraction. -/
def Remaining (P : Spec S) :=
  ∀ {Γ A b a T L E}, R P Γ (app (lam A b) a) T → Red A (pi L E) →
    (∀ Y, Red A Y → ¬ TypeChange.Tree Y) → ChangeDomain.Apart P Γ b a →
    Miss P Γ A → HeadCall.Recover P Γ (b.inst a)

theorem restrict (k : Remaining P) : NeutralCase.Function P := by
  intro Γ A b a T L E h r y z
  obtain ⟨_, _, w, u, _⟩ := Pair.appInv h
  obtain ⟨_, _, q, d, _⟩ := Repair.generation w
  obtain ⟨_, _, eq, l, _⟩ := q.pi_inv
  cases eq
  exact k h r y z (obstructs z .refl .refl d u (.red l))

theorem criterion :
    (∀ (S : Type u) (P : Spec S), EP P) ↔ Remaining Universal.Ω ∧ NeutralCase.Other Universal.Ω := by
  apply NeutralCase.criterion.trans
  exact ⟨fun ⟨k, h⟩ => ⟨fun g r y z _ => k g r y z, h⟩,
    fun ⟨k, h⟩ => ⟨restrict k, h⟩⟩

end FrontierResearch.FamilyRoute
