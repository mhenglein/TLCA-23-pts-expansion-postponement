import FrontierResearch.DependentTransportCheck
import FrontierResearch.DependentTransportFirst

namespace FrontierResearch.DependentTransport
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open SupplyReturn (layer layerDev layerPlug layerMono Reaches Allowed)

open ContextStep (underOne tagged)
open ContextInput (checker)
open Demand (Uses)

/-- A single loss of a sorted normal return. A divergent return
    is allowed here, so this is not an EP counterexample criterion. -/
structure Return (P : Spec S) (Γ : List (Tm S)) (a A B : Tm S) : Prop where
  arg : NF a
  dom : NF A
  cod : NF B
  typed : R P Γ a A
  sorted : ∃ s, R P Γ (pi A B) (sort s)
  bad : ¬ Reaches P Γ (B.inst a)

theorem Return.active (d : Return P Γ a A B) :
    (∃ L b, a = lam L b) ∧ ¬ Allowed a A ∧ Uses 0 B := by
  obtain ⟨_, w⟩ := d.sorted
  obtain ⟨_, _, x, y, _⟩ := Pair.form w
  have h : ¬ Allowed a A := by
    intro v
    obtain ⟨_, t, n, z⟩ := SupplyReturn.normalize d.dom x y d.cod d.arg d.typed (.red .refl) v
    exact d.bad ⟨_, _, t, n, z⟩
  refine ⟨Classical.byContradiction (fun l => h (.nonLam (fun eq => l ⟨_, _, eq⟩) _)), h, ?_⟩
  exact Classical.byContradiction (fun n =>
    d.bad ⟨_, _, .refl, SupplyReturn.noCall d.cod n d.arg, instantiate y d.typed⟩)

theorem Call.toReturn (r : ContextInput.Rules P e) (g : Call P Γ f a A B)
    (h : ¬ Done P Γ (app f a) (B.inst a)) :
    Return P Γ a A B ∨
      ∃ b, f = lam A b ∧ Return P (checker e A B :: Γ) (sh a) (sh A)
        (tagged (var 0) (underOne b)) := by
  rcases g.split h with u | ⟨b, X, _, j, n, d, l, v, _, bad⟩
  · exact .inl ⟨g.arg, g.dom, g.cod, g.input, g.sorted, u⟩
  obtain ⟨_, u⟩ := g.sorted
  have y := ContextInput.prepare r u
  exact .inr ⟨_, j, g.arg.ren _, g.dom.ren _,
    .app (.app .var .var (by intro _ _ eq; cases eq)) (n.ren _) (by intro _ _ eq; cases eq),
    .wk g.input y, ⟨_, checked r u d⟩, fun k => bad (checkNormal (valid g.input) g.arg k l v)⟩

/-- If the returned type has a normal form, it gives a genuine
    counterexample. Exact substitution already sorts the raw return. -/
theorem Return.refutes (d : Return P Γ a A B) (r : Red (B.inst a) X) (n : NF X) : ¬ EP P := by
  intro h
  obtain ⟨_, u⟩ := d.sorted
  obtain ⟨_, v⟩ := codomain u
  have x := Subject.reduction (Subject.sound (instantiate v d.typed)) r
  exact d.bad ⟨_, _, r, n, Repair.exactSort (Repair.drop (h _ _ _ x))⟩

theorem Hit.returnAbove (r : ContextInput.Rules P e) (h : Hit P Γ σ m) :
    ∃ Δ a A B, Return P (Δ ++ Γ) a A B := by
  induction h with
  | root _ _ g n =>
    rcases g.toReturn r n with t | ⟨_, _, t⟩
    · exact ⟨[], _, _, _, t⟩
    · exact ⟨[_], _, _, _, t⟩
  | left _ j | right _ j | annotation _ _ j => exact j
  | @body Γ σ A b m X s _ _ _ _ _ j =>
    obtain ⟨Δ, _, _, _, h⟩ := j
    exact ⟨Δ ++ [X], _, _, _, by rw [List.append_assoc]; exact h⟩



theorem First.returnAbove (r : ContextInput.Rules P e) (h : First P Γ Z σ) :
    ∃ Δ a A B, Return P (Δ ++ Γ) a A B := by
  induction h with
  | here _ _ t => exact t.returnAbove r
  | earlier _ j => exact j

end FrontierResearch.DependentTransport
