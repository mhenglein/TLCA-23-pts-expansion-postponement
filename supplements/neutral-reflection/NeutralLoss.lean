import NeutralApplication

/-! A persistent restriction on a single specialized local domain. -/
namespace FrontierResearch.NeutralReflect
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open NormalTelescope (Tel Rules ClosedSpecializes prod Supply lifted seven sevenNF)
open ClosedReturn (Lost)
open PrincipalSupply (WN)
open TwoActual (Six)
open Delay (advance)
variable {e : S} {Z : List (Tm S)} {k lo : Nat}

theorem advanceProd (k : Nat) (A B : Tm S) :
    advance k (pi A B) = pi (advance k A) (advance k B) := by
  induction k generalizing A B with
  | zero => rfl
  | succ k ih => exact ih (dev A) (dev B)

/-- A row of product domains followed by a normal tail, read in
declaration order. A domain may contain the earlier variables. -/
inductive Row : Tm S → Prop where
  | done {m : Tm S} : NF m → Row m
  | step {A B : Tm S} : ReachesShallow A → Row B → Row (pi A B)

theorem recoverRow (r : Rules P e) (test : ClosedSpecializes P e)
    (b : Built P Γ) (u : Row T) (d : D P Γ T (sort s)) :
    ∃ V, Red T V ∧ R P Γ V (sort s) := by
  induction u generalizing s Γ with
  | done n => exact ⟨_, .refl, ((b.covered r test).answer r test n d).sort⟩
  | step h _ ih =>
    cases Uniqueness.view d with
    | prod x y rule eq =>
      obtain ⟨_, Y, l, a, p⟩ := reached r test (b.covered r test) h x
      obtain ⟨_, k, z⟩ := ih (.cons b a p) (Subject.narrow (.cons .same l a) y)
      cases Uniqueness.sortEq eq
      exact ⟨_, .pi l k, .prod a z rule⟩

/-- After k developments this one declaration never reaches even an
application of two normal terms. The index is fixed for all further reductions. -/
def Hard (Δ : List (Tm S)) (σ : Nat → Tm S) (k : Nat) :=
  ∃ Ξ A Γ, Δ = Ξ ++ A :: Γ ∧ ¬ ReachesShallow (advance k (A.sub (lifted Γ σ)))

theorem rowOf (h : ¬ Hard Δ σ k) (n : Row (advance k (B.sub (lifted Δ σ)))) :
    Row (advance k ((prod Δ B).sub σ)) := by
  induction Δ generalizing B with
  | nil => exact n
  | cons A Δ ih =>
    have u : ReachesShallow (advance k (A.sub (lifted Δ σ))) :=
      Classical.byContradiction fun x => h ⟨[], _, _, rfl, x⟩
    have v : ¬ Hard Δ σ k := by
      rintro ⟨Ξ, C, Γ, rfl, x⟩
      exact h ⟨A :: Ξ, C, Γ, rfl, x⟩
    rw [prod]
    apply ih v
    rw [sub, advanceProd]
    exact .step u n

theorem suffix (r : Rules P e) (six : Six P e lo) (z : Tel P Z)
    (v : Supply P Z [] σ) (l : 2 ≤ Δ.length)
    (t : R P Z (prod Δ (seven e)) (sort e))
    (j : Lost P [] (advance k (ClosedReturn.test e (prod Z (sort e))
      (lam (prod Z (sort e)) (ClosedReturn.run Z σ))
      (NormalTelescope.abs Z (prod Δ (seven e)))))) : Hard Δ σ k := by
  apply Classical.byContradiction
  intro h
  have n : (seven e).sub (lifted Δ σ) = seven e := by
    match Δ with
    | [] | [_] => simp at l
    | _ :: _ :: _ => rfl
  have u := rowOf h (B := seven e)
    (by
      rw [n, (sevenNF e).frozen (Budget.later (Nat.zero_le k) (seven e))]
      exact .done (sevenNF e))
  have d := transport (Subject.sound t) (v.ordinary z)
  obtain ⟨_, p, y⟩ := recoverRow r ((TwoActual.sixth r lo).mpr six) .nil u
    (Subject.reduction d (Budget.later (Nat.zero_le k) _))
  have q := (ClosedReturn.reveal e (prod Z (sort e)) _ _).trans (ClosedReturn.runRed r z t σ)
  exact j ((Budget.mapRed k q).trans p) e y

theorem Hard.later (h : Hard Δ σ k) {j : Nat} (l : k ≤ j) : Hard Δ σ j := by
  obtain ⟨_, A, Γ, rfl, b⟩ := h
  refine ⟨_, _, _, rfl, ?_⟩
  rintro ⟨_, p, y⟩
  exact b ⟨_, (Budget.later l _).trans p, y⟩

theorem Hard.divergent (h : Hard Δ σ k) : NormalLoss.Divergent Δ σ := by
  obtain ⟨_, A, Γ, rfl, b⟩ := h
  refine ⟨_, _, _, rfl, ?_⟩
  rintro ⟨_, p, n⟩
  exact b ⟨_, n.down ((Conv.red (Budget.later (Nat.zero_le k) _)).symm.trans (.red p)), .nf n⟩

theorem Hard.fixed (h : Hard Δ σ k) :
    ∃ Ξ A Γ, Δ = Ξ ++ A :: Γ ∧
      ∀ ⦃V⦄, Red (advance k (A.sub (lifted Γ σ))) V →
        ¬ WN V ∧ ∀ ⦃f a⦄, Red V (app f a) → ¬ (WN f ∧ WN a) := by
  obtain ⟨_, _, _, rfl, b⟩ := h
  refine ⟨_, _, _, rfl, ?_⟩
  intro V p
  constructor
  · rintro ⟨_, l, n⟩
    exact b ⟨_, p.trans l, .nf n⟩
  · rintro f a r ⟨x, y⟩
    exact b (parts (p.trans r) x y)

end FrontierResearch.NeutralReflect
