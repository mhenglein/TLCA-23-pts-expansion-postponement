import FrontierResearch.ClosedReturnSuffix

namespace FrontierResearch.ClosedReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open LambdaInput (Cofinal)
open NormalTelescope (prod feed skip dummy system)
open NormalReturn (arr)

open NormalTelescope (seven closeAbs closeProd)
open Delay (advance)
variable {lo : Nat}

/-- Exactly the source of the fixed seven-node test, with all
    its locals made explicit in the body as product domains. -/
def Long (P : Spec S) (e : S) (lo : Nat) (L b a : Tm S) :=
  ∃ Z Δ σ, 0 < Z.length ∧ lo < (Δ : List (Tm S)).length ∧ 2 ≤ Δ.length ∧
    Tel P Z ∧ Supply P Z [] σ ∧ Tel P (Δ ++ Z) ∧ R P (Δ ++ Z) (seven e) (sort e) ∧
    R P Z (prod Δ (seven e)) (sort e) ∧ NF (prod Δ (seven e)) ∧
    L = prod Z (sort e) ∧ b = run Z σ ∧ a = NormalTelescope.abs Z (prod Δ (seven e))

theorem Long.shape (w : Long P e lo L b a) : Shape P e L b a := by
  obtain ⟨_, _, _, l, _, _, z, d, _, _, x, v, eq, h, t⟩ := w
  exact ⟨_, _, _, l, z, d, x, v, eq, h, t⟩

def LongTail (P : Spec S) (e : S) (lo : Nat) :=
  ∃ L b a, Long P e lo L b a ∧ Eligible P e L b a ∧
    ∃ k, 6 ≤ k ∧ Lost P [] (advance k (test e L (lam L b) a))

def LongSix (P : Spec S) (e : S) (lo : Nat) :=
  ∀ {L b a}, Long P e lo L b a → Eligible P e L b a → ∀ k, 6 ≤ k →
    ∃ t, R P [] (advance k (test e L (lam L b) a)) (sort t)

theorem extractLong (r : Rules P e) (h : ¬ ClosedSeven P e lo) : LongTail P e lo := by
  apply Classical.byContradiction
  intro n
  apply h
  intro Z Δ σ i j z y u x v d
  by_cases l : 0 < Z.length
  · obtain ⟨f, w⟩ := runTyped r z d
    let E := prod Δ (seven e)
    have t : Data P e (prod Z (sort e)) (run Z σ) (NormalTelescope.abs Z E) :=
      ⟨closeProd r z (z.valid.sorts r.ax), f, closeAbs r z x (z.valid.sorts r.ax), w, z.normalAbs v⟩
    apply Classical.byContradiction
    intro no
    have g := Miss.failure r (L := prod Z (sort e)) (b := run Z σ)
      (a := NormalTelescope.abs Z E) ⟨t, fun k => no (k.red (runRed r z x σ))⟩
    have q : Long P e lo (prod Z (sort e)) (run Z σ) (NormalTelescope.abs Z E) :=
      ⟨_, _, _, l, i, j, z, d, y, u, x, v, rfl, rfl, rfl⟩
    obtain ⟨k, p, u⟩ := g.loss
    apply n
    refine ⟨_, _, _, q, eligible q.shape g, 3 + k, by omega, ?_⟩
    rw [revealMore r t]
    exact u
  · cases Z with
    | cons => exact (l (Nat.zero_lt_succ _)).elim
    | nil =>
      rw [NormalTelescope.closed x]
      intro V w
      cases v.frozen w
      exact ⟨_, _, .refl, x⟩

theorem noLong (h : LongSix P e lo) : ¬ LongTail P e lo := by
  rintro ⟨_, _, _, q, g, _, l, n⟩
  obtain ⟨_, y⟩ := h q g _ l
  exact n .refl _ y

theorem universalLong (lo : Nat) :
    (∀ (I : Type u) (Q : Spec I), EP Q) ↔ LongSix system none lo :=
  ⟨fun t {_ _ _} _ => universalSix.mp t, fun h => Classical.byContradiction fun k =>
    noLong h (extractLong NormalTelescope.rules (fun x => k ((universalSeven lo).mpr x)))⟩

theorem singleLong (lo : Nat) : EP Delay.P ↔ LongSix Delay.P () lo :=
  ⟨fun t {_ _ _} _ => singleSix.mp t, fun h => Classical.byContradiction fun k =>
    noLong h (extractLong NormalTelescope.starRules (fun x => k ((singleSeven lo).mpr x)))⟩

theorem universalLongTail (lo : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ LongTail system none lo :=
  ⟨fun h => extractLong NormalTelescope.rules (fun x => h ((universalSeven lo).mpr x)),
    fun h t => noLong ((universalLong lo).mp t) h⟩

theorem singleLongTail (lo : Nat) : (¬ EP Delay.P) ↔ LongTail Delay.P () lo :=
  ⟨fun h => extractLong NormalTelescope.starRules (fun x => h ((singleSeven lo).mpr x)),
    fun h t => noLong ((singleLong lo).mp t) h⟩


end FrontierResearch.ClosedReturn
