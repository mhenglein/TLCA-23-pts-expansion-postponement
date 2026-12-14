import WorldProduct

namespace FrontierResearch.ClosedWorld
open Tm Regular Root
open Spines (Spine feed convRen renId changeH expandH feedRed Stuck neutralStep)
open Alternating (Node Pool Incl usePool)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open UpperCall (Moves)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M J : Pool S}
  {Γ Δ Ξ Z : List (Tm S)} {ρ τ : Nat → Nat} {j : Nat}
  {X Y A B T U f d k i m n b : Tm S} {xs : List (Tm S)}

open LambdaInput (Cofinal)
open NormalTelescope (prod)

/-- At each valid reduction of the older declarations test the original
    head declaration. A later repair transports back to this very prefix. -/
theorem extendIff (a : R P Γ A (sort s)) :
    World P (A :: Γ) ↔ World P Γ ∧
      ∀ ⦃Δ⦄, Moves Γ Δ → Valid P .only Δ → Cofinal P Δ A := by
  constructor
  · intro v
    refine ⟨v.tail, ?_⟩
    intro Δ p u X d
    obtain ⟨_, q, y⟩ := v.later (.cons d p)
    cases q with
    | cons k t =>
      obtain ⟨_, f⟩ := ProductHead.previous (y.vars .zero)
      exact ⟨_, _, k, back t u f⟩
  · rintro ⟨v, h⟩
    refine ⟨v.valid.extend a, ?_⟩
    intro Δ p
    cases p with
    | cons d q =>
      obtain ⟨_, k, u⟩ := v.later q
      obtain ⟨_, _, l, f⟩ := h (trans q k) u d
      exact ⟨_, .cons l k, u.extend f⟩

theorem singleIff (a : R P [] A (sort s)) : World P [A] ↔ Cofinal P [] A := by
  rw [extendIff a]
  constructor
  · exact fun h => h.2 .nil (empty P).valid
  · intro h
    refine ⟨empty P, ?_⟩
    intro Δ p _
    cases p
    exact h

theorem handlesOfEP (ep : EP P) (x : D P Γ m T) : Handles P Γ m T := by
  intro V q
  obtain ⟨_, p, y⟩ := Repair.drop (ep _ _ _ (Subject.reduction x q))
  exact ⟨_, _, .refl, p, y⟩

theorem aliveOfHandles (h : Handles P Γ m T) : Alive P Γ m := by
  intro V p
  obtain ⟨_, _, q, _, y⟩ := h p
  exact ⟨_, q, _, y⟩

/-- A failure yields one closed R-sorted term with a reduct below
    which even an unrelated assignment is impossible. -/
theorem loss (r : Rules P e) (fail : ¬ EP P) :
    ∃ A, R P [] A (sort e) ∧ ¬ Alive P [] A := by
  obtain ⟨Γ, T, b, X, c, s, a, _, f, _, d, _, _, n, q, bad⟩ :=
    (UpperCall.criterion r).literal.mp fail
  have u := instantiate f d
  refine ⟨prod Γ (b.inst (lam X c)), build r (valid a) (empty P).valid ?_, ?_⟩
  · rw [List.append_nil]
    exact u
  · exact fun h => bad (descend (valid a) h q)

theorem allWorlds (r : Rules P e) (ep : EP P) (v : Valid P .only Γ) : World P Γ := by
  have u := (empty P).valid
  have d : R P [] (prod Γ (sort e)) (sort e) :=
    build r v u ((validAppend v u).sorts r.ax)
  exact (worldIff r v).mpr (aliveOfHandles (handlesOfEP ep (Subject.sound d)))

theorem one (r : Rules P e) :
    EP P ↔ ∀ A, R P [] A (sort e) → World P [A] := by
  constructor
  · exact fun h _ d => allWorlds r h ((empty P).valid.extend d)
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨_, x, bad⟩ := loss r no
    apply bad
    intro V q
    obtain ⟨_, _, y, z⟩ := (singleIff x).mp (h _ x) q
    exact ⟨_, y, _, z⟩

theorem allIff (r : Rules P e) :
    EP P ↔ ∀ Γ, Valid P .only Γ → World P Γ :=
  ⟨fun h _ => allWorlds r h, fun h => (one r).mpr (fun _ x => h _ ((empty P).valid.extend x))⟩

end FrontierResearch.ClosedWorld
