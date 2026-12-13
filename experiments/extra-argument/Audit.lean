import FrontierResearch.ExtraArgument.Bound
import FrontierResearch.ExtraArgument.Persistence
import FrontierResearch.ExtraArgument.Runs

open FrontierResearch FrontierResearch.Tm FrontierResearch.ExtraArgument

-- Spell out the binder indices, the direction of reduction, and the
-- reduction-only typing at every stage independently of Visit and Literal.
example : ∃ (Γ : List (Tm Unit)) (U A : Nat → Tm Unit), Γ.length = 1 ∧
    ∀ i, R Delay.P Γ (U i) (sort ()) ∧
      Red (U i) (pi (U (i+1)) (app (app (var 1) (A i)) (lam (sort ()) (var 1)))) ∧
      ∀ V : Tm Unit, ¬ Conv (A i) (V.ren Nat.succ) := by
  obtain ⟨Γ, U, A, size, _, chain⟩ := dependentChain
  exact ⟨Γ, U, A, size, chain⟩

-- The same three-sort context works before n is chosen, with the
-- literal annotation r and no required β steps at the finite visits.
example : ∃ Γ : List Mixed.T, Γ.length = 1 ∧ ∀ n : Nat, ∃ U : Nat → Mixed.T,
    (∀ i, R Mixed.table Γ (U i) (sort .q)) ∧ ∀ i, i < n → ∃ a,
      Red (U i) (pi (U (i+1)) (app (app (var 1) a) (lam (sort .r) (var 1)))) ∧
      ∀ V : Mixed.T, ¬ Conv a (V.ren Nat.succ) := by
  refine ⟨Mixed.ctx, rfl, fun n => ?_⟩
  obtain ⟨U, typed, steps⟩ := Mixed.many n
  exact ⟨U, fun i => (typed i).2, steps⟩

#print axioms FrontierResearch.ExtraArgument.Bound.carries
#print axioms FrontierResearch.ExtraArgument.Bound.self
#print axioms FrontierResearch.ExtraArgument.Bound.bound
#print axioms FrontierResearch.ExtraArgument.Bound.boundY
#print axioms FrontierResearch.ExtraArgument.Mixed.badDeclaration
#print axioms FrontierResearch.ExtraArgument.Mixed.declared
#print axioms FrontierResearch.ExtraArgument.Mixed.project
#print axioms FrontierResearch.ExtraArgument.Mixed.dependent
#print axioms FrontierResearch.ExtraArgument.Mixed.active
#print axioms FrontierResearch.ExtraArgument.Mixed.wrapTyped
#print axioms FrontierResearch.ExtraArgument.Mixed.both
#print axioms FrontierResearch.ExtraArgument.Mixed.many
#print axioms FrontierResearch.ExtraArgument.usesY
#print axioms FrontierResearch.ExtraArgument.plainIndependent
#print axioms FrontierResearch.ExtraArgument.alwaysStar
#print axioms FrontierResearch.ExtraArgument.different
#print axioms FrontierResearch.ExtraArgument.hidden
#print axioms FrontierResearch.ExtraArgument.noShort
#print axioms FrontierResearch.ExtraArgument.persists
#print axioms FrontierResearch.ExtraArgument.infinite
#print axioms FrontierResearch.ExtraArgument.everyDomain
#print axioms FrontierResearch.ExtraArgument.literal
#print axioms FrontierResearch.ExtraArgument.counterexample
#print axioms FrontierResearch.ExtraArgument.dependentChain
#print axioms FrontierResearch.ExtraArgument.Mixed.stepTyped
#print axioms FrontierResearch.ExtraArgument.Mixed.typed
#print axioms FrontierResearch.ExtraArgument.Mixed.expose
#print axioms FrontierResearch.ExtraArgument.Mixed.visitsInBlock
#print axioms FrontierResearch.ExtraArgument.Mixed.repeatable
#print axioms FrontierResearch.ExtraArgument.Mixed.layersTyped
#print axioms FrontierResearch.ExtraArgument.openStage
#print axioms FrontierResearch.ExtraArgument.specialized
#print axioms FrontierResearch.ExtraArgument.unfoldStream
#print axioms FrontierResearch.ExtraArgument.openSeed
#print axioms FrontierResearch.ExtraArgument.opTyped
#print axioms FrontierResearch.ExtraArgument.labelTyped
#print axioms FrontierResearch.ExtraArgument.allR
#print axioms FrontierResearch.ExtraArgument.first
#print axioms FrontierResearch.ExtraArgument.visits
