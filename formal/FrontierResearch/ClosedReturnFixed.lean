import FrontierResearch.ClosedReturnIdentity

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

open Delay (advance)

/-- Only the normal body varies. Both type annotations of the
    closed redex are fixed. -/
def One (P : Spec S) (e : S) :=
  ∀ {m}, NF m → R P [H e] m (sort e) →
    Cofinal P [] (app (lam (H e) m) (identity e))

theorem one (r : Rules P e) (p : EP P) : One P e := by
  intro m n x
  obtain ⟨u, v, h, y⟩ := fixed r
  exact ofEP p h y u v (.abs x (.prod h ((valid x).sorts r.ax) (r.rule _))) (.lam u n)

theorem useOne (r : Rules P e) (h : One P e) : Redex P e := by
  intro L b A c x u _ n f m
  have t := toFixed r (show Data P e L b (lam A c) from ⟨x, f, u, m, n⟩)
  exact (h t.parts.2.1 t.parts.2.2).red (reveal e L _ _)

theorem universalOne : (∀ (I : Type u) (Q : Spec I), EP Q) ↔ One system none :=
  ⟨fun t => one NormalTelescope.rules (NormalTelescope.systemEP t),
    fun h => universalRedex.mpr (useOne NormalTelescope.rules h)⟩

theorem singleOne : EP Delay.P ↔ One Delay.P () :=
  ⟨one NormalTelescope.starRules, fun h => singleRedex.mpr (useOne NormalTelescope.starRules h)⟩

theorem revealSteps (r : Rules P e) (h : Data P e L b a) :
    advance 3 (test e L (lam L b) a) = app (lam L b) a := by
  have p : NF (arr L (sort e)) := .pi h.parts.1 .sort
  have q := (toFixed r h).first
  unfold test
  rw [advance, q, expose]
  have v := h.right.frozen (Par.id _).triangle.red
  have w := h.left.frozen (Par.id _).triangle.red
  have x := p.frozen (Par.id _).triangle.red
  change advance 1 (app (app (lam (dev (arr L (sort e))) (var 0)) (dev (lam L b))) (dev a)) = _
  rw [v, w, x]
  change app (dev (lam L b)) (dev a) = _
  rw [v, w]

theorem revealMore (r : Rules P e) (h : Data P e L b a) (k : Nat) :
    advance (3+k) (test e L (lam L b) a) = advance k (app (lam L b) a) := by
  rw [Budget.compose, revealSteps r h]

/-- Every one of the first five developments keeps the original sort. -/
theorem firstFive (r : Rules P e) (h : Data P e L b a) (k : Nat) (l : k ≤ 5) :
    R P [] (advance k (test e L (lam L b) a)) (sort e) := by
  by_cases d : k ≤ 2
  · exact (toFixed r h).early k d
  obtain ⟨j, v, t⟩ : ∃ j, k = 3 + j ∧ j ≤ 2 := ⟨k - 3, by omega, by omega⟩
  rw [v, revealMore r h]
  exact h.early j t


end FrontierResearch.ClosedReturn
