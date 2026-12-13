import FrontierResearch.ExtraArgument.Literal.Chain

open FrontierResearch Tm Regular
open FrontierResearch.ExtraArgument.Literal
open PairWitness (up)
open PairWitness.Controls (Q E r)

example :
    ∃ w : Nat → T, R Q ctx (w 0) E ∧ D Q ctx (w 0) E ∧
      (∀ i, ∃ t, D Q ctx (w i) (sort t)) ∧
      ∀ i, ∃ a, Red (w i) (pi (w (i+1)) (app (app (var 1) a) (lam (sort r) (var 1)))) ∧
        ∀ z, ¬ Conv a (up z) := counterexample

example : R Q ctx action actionTy := actionTyped
example {Z : T} : ¬ D Q [E] (pi (sort r) (var 1)) Z := bare
example {α : Type} (rel : α → α → Prop) (wf : WellFounded rel) :
    ¬ ∃ rank : T → α, ∀ m X : T, (∃ t, D Q ctx m (sort t)) → Visit m X → rel (rank X) (rank m) :=
  noDescent rel wf

#print axioms FrontierResearch.ExtraArgument.Literal.tableOK
#print axioms FrontierResearch.ExtraArgument.Literal.accepts
#print axioms FrontierResearch.ExtraArgument.Literal.seed
#print axioms FrontierResearch.ExtraArgument.Literal.typed
#print axioms FrontierResearch.ExtraArgument.Literal.expose
#print axioms FrontierResearch.ExtraArgument.Literal.familyStep
#print axioms FrontierResearch.ExtraArgument.Literal.visit
#print axioms FrontierResearch.ExtraArgument.Literal.allSorted
#print axioms FrontierResearch.ExtraArgument.Literal.counterexample
#print axioms FrontierResearch.ExtraArgument.Literal.noDescent
#print axioms FrontierResearch.ExtraArgument.Literal.sound
#print axioms FrontierResearch.ExtraArgument.Literal.built
#print axioms FrontierResearch.ExtraArgument.Literal.empty
#print axioms FrontierResearch.ExtraArgument.Literal.Means.more
#print axioms FrontierResearch.ExtraArgument.Literal.readRen
#print axioms FrontierResearch.ExtraArgument.Literal.readInst
#print axioms FrontierResearch.ExtraArgument.Literal.readRed
#print axioms FrontierResearch.ExtraArgument.Literal.declared
#print axioms FrontierResearch.ExtraArgument.Literal.project
#print axioms FrontierResearch.ExtraArgument.Literal.actionTyped
#print axioms FrontierResearch.ExtraArgument.Literal.dependent
#print axioms FrontierResearch.ExtraArgument.Literal.fire
#print axioms FrontierResearch.ExtraArgument.Literal.bare
#print axioms FrontierResearch.ExtraArgument.Literal.unfoldStage
