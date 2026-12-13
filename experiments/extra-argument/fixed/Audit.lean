import FrontierResearch.ExtraArgument.Fixed.Position

open FrontierResearch Tm Regular
open FrontierResearch.ExtraArgument
open FrontierResearch.ExtraArgument.Fixed
open PairWitness (nodes up)
open HeadCall (CanType)
universe v

-- Independently spell out the fixed subject, the exposed product,
-- the full context quantifier and the historical target.
example :
    (∀ {Γ X}, Valid (PairWitness.extend Universal.Ω none) .only Γ →
      D Θ Γ (lam (sort PairWitness.testSort) (var 1)) X →
      ∃ Y, R Θ Γ (lam (sort PairWitness.testSort) (var 1)) Y) ↔
    (∀ {Γ s Z}, (∃ a i, s = PairWitness.old (Universal.tag a i)) → Prior Γ →
      R Θ Γ (app (up (lam Z (pi E (app (var 2) (lam (sort s) (var 2)))))) (var 0)) E →
      ∃ Y, R Θ ((call s Z) :: Γ) (lam Rr (var 1)) Y) := fixedSharp

example : (∀ (I : Type v) (P : Spec I), EP P) ↔ SharpTest := sharpCriterion
example : (∀ (I : Type v) (P : Spec I), EP P) ↔
    ∀ {Γ Z}, R Θ Γ (start Z) E → ∃ Y, R Θ (start Z :: Γ) N Y := sevenCriterion

example {Γ : List T} (v : Valid Θ .only Γ) :
    Prior Γ ↔ ∀ Δ U Ξ, Γ = Ξ ++ U :: Δ →
      (∃ X, D Θ (U :: Δ) N X) → ∃ Y, R Θ (U :: Δ) N Y := priorIff v

example {Γ U p X} (u : R Θ Γ U (sort p)) (d : D Θ (U :: Γ) N X) :
    (∃ Y, R Θ (U :: Γ) N Y) ↔
    ∃ A B, Red U (pi A B) ∧ ∃ Y, R Θ Γ (pi A B) Y := criterion u ⟨_,d⟩

example {Γ s Z} (u : R Θ Γ (call s Z) E) :
    (∃ X, R Θ (call s Z :: Γ) N X) ↔
      ∃ Y, R Θ Γ (pi E (app (var 2) (lam (sort s) (var 2)))) Y := callExact u

example {Γ : List T} {X : T} (t : Γ.map (Guard.changeSort collapse) = Γ)
    (v : Valid Θ .only Γ) (d : D Θ Γ N X)
    (test : ∀ U ∈ Γ, (∃ A B, Red U (pi A B)) →
      ∃ A B, Red U (pi A B) ∧ (nodes (pi A B) < 9 ∨ (NF (pi A B) ∧ Bodies (pi A B)))) :
    ∃ Y, R Θ Γ N Y := threeContext t v d test

example {I : Type v} {P : Spec I} {Γ m X} (h : NF m) (g : Check m)
    (v : Prepared P Γ) (d : D P Γ m X) : ∃ Y, Red X Y ∧ R P Γ m Y := restore h g v d

private theorem ee : R Θ [] E E := .ax gate.base

-- A nonvacuous r call, its actual answer and a failed premise.
example : ∃ Γ Z, R Θ Γ (start Z) E ∧ Ordinary Γ (start Z) ∧ Answer Γ (start Z) := by
  have x := Has.wk ee ee
  have q' := Has.prod ee x gate.other
  have e' := Has.prod ee x gate.self
  have w := startTyped q' e' (.red .refl)
  have k := PairWitness.forms gate q'
  have y := (Early.demand gate (Has.wk e' k)).mpr ⟨_,.refl,.wk q' k⟩
  exact ⟨_,_,w,ordinaryStart w,liftAnswer w (step _).red y⟩

example : Valid Θ .only [E] ∧ ¬ Ordinary [] E ∧ ¬ Answer [] E := by
  refine ⟨(valid ee).extend ee,?_,?_⟩
  · intro h
    obtain ⟨_,_,l⟩ := reaches h
    cases l.red.fromSort
  · intro h
    obtain ⟨_,l,z⟩ := (Early.demand gate ee).mp h
    obtain ⟨_,_,rfl⟩ := isProduct (Subject.sound z)
    cases l.fromSort

-- A real one-sort table inside Θ. Its literal tagged projection passes
-- the seven-node test despite failing the restricted Returns grammar.
private def smallTable : FiniteTable.Table Nat := ⟨[(0,0)],[(0,0,0)]⟩
private def s0 := code smallTable 0

example : ∃ Γ Z, Tagged s0 ∧ Prior Γ ∧ R Θ Γ (call s0 Z) E ∧
    Ordinary Γ (call s0 Z) ∧ Answer Γ (call s0 Z) ∧ ¬ Returns (inner s0) := by
  have a : Θ.ax s0 s0 := ⟨rfl,.head _⟩
  have b : Θ.rule s0 s0 s0 := ⟨rfl,rfl,.head _⟩
  have x : R Θ [] (sort s0) (sort s0) := .ax a
  have t : Tagged s0 := ⟨_,_,rfl⟩
  have g : Prior [] := ⟨valid ee, by intro _ _ l; cases l⟩
  obtain ⟨k,v,h⟩ := packTagged g t t t a b x x (.red .refl)
  have p : Prepared Θ [] := ⟨valid ee, by intro _ _ l; cases l⟩
  have m := (p.extend k (.pi (.pi .sort .sort) .sort)).extend (.wk x k) .sort
  have d := callOrdinary h
  refine ⟨_,_,t,v,h,d,normalCase h d m (callStep _ _).red (innerNormal _) ?_,?_⟩
  · change Check (pi E (app (var 2) (lam (sort s0) (var 2))))
    simp [E, Check, Spine]
  · intro z
    cases z with
    | pi _ u =>
      cases u with
      | app _ j =>
        cases j with
        | proj y => rcases y with y|y <;> cases y

-- k (λx:e.k (λd:e.d)) at e. The syntactic cutoffs really can be
-- missed by a well typed normal term. Such a miss alone proves nothing.
private def funType : T := pi (pi E E) E
private def exampleTerm : T := app (var 0) (lam E (app (var 1) (lam E (var 0))))

example : nodes exampleTerm = 9 ∧ NF exampleTerm ∧ ¬ Check exampleTerm ∧
    ¬ Bodies exampleTerm ∧ R Θ [funType] exampleTerm E := by
  refine ⟨rfl,.app .var (.lam .sort (.app .var (.lam .sort .var)
    (by intro _ _ z; cases z))) (by intro _ _ z; cases z),?_,?_,?_⟩
  · intro h
    exact h.2.2.2.2 rfl
  · intro h
    exact h.2.2.2 rfl
  · have j := Has.prod ee (.wk ee ee) gate.self
    have k := Has.prod j (.wk ee j) gate.self
    have l := Has.wk ee k
    have m := Has.wk l l
    have id' := Has.abs (.start m) (.prod m (.wk m m) gate.self)
    have inner' := Has.app (B := E) (.wk (.start k) l) id'
    exact .app (B := E) (.start k) (.abs inner' (.wk j k))

example : Returns (pi E (app (var 2) (lam Rr (var 1)))) := .pi .sort (.app .var (.proj (.inl rfl)))
example : ¬ Returns (pi E (app (var 2) (lam Rr (app (var 1) (var 0))))) := by
  intro y
  cases y with | pi _ b => cases b with | app _ l => cases l

-- A three-sort product at exactly nine nodes, outside Shape and still
-- R-typable. It is Πw:e.k (λd:e.f d) in f:(e → e), k:((e → e) → e).
private def nine : T := pi E (app (var 1) (lam E (app (var 3) (var 0))))

example : nodes nine = 9 ∧ NF nine ∧ ¬ Bodies nine ∧ ¬ Shape nine ∧
    Three [funType, pi E E] ∧ R Θ [funType, pi E E] nine (sort q) := by
  refine ⟨rfl, .pi .sort (.app .var (.lam .sort (.app .var .var
    (by intro _ _ z; cases z))) (by intro _ _ z; cases z)), ?_, ?_, rfl, ?_⟩
  · intro h
    exact h.2.2.2.2 rfl
  · intro h
    rcases h.2 with g|g
    · cases g with | app _ a => cases a
    · exact g.2.2.2.2.2 rfl
  · have j := Has.prod ee (.wk ee ee) gate.self
    have k := Has.prod j (.wk ee j) gate.self
    have k' := Has.wk k j
    have w := Has.wk (.wk ee j) k'
    have d := Has.wk w w
    have f := Has.wk (.wk (.wk (.start j) k') w) d
    have arg := Has.abs (Has.app (B := E) f (.start d)) (.prod d (.wk d d) gate.self)
    exact .prod w (.app (B := E) (.wk (.start k') w) arg) gate.other

-- y is older than an arbitrary list of later declarations Ξ.
example {Δ Ξ : List T} {U : T} (v : Valid Θ .only (Ξ ++ U :: Δ)) :
    ((∃ X, D Θ (Ξ ++ U :: Δ) (lam Rr (var (Ξ.length+1))) X) ↔
      ∃ X, D Θ (U :: Δ) (lam Rr (var 1)) X) ∧
    ((∃ X, R Θ (Ξ ++ U :: Δ) (lam Rr (var (Ξ.length+1))) X) ↔
      ∃ X, R Θ (U :: Δ) (lam Rr (var 1)) X) := position v

#print axioms FrontierResearch.ExtraArgument.Fixed.body
#print axioms FrontierResearch.ExtraArgument.Fixed.stable
#print axioms FrontierResearch.ExtraArgument.Fixed.shape
#print axioms FrontierResearch.ExtraArgument.Fixed.smallShape
#print axioms FrontierResearch.ExtraArgument.Fixed.prepare
#print axioms FrontierResearch.ExtraArgument.Fixed.lastArgTyped
#print axioms FrontierResearch.ExtraArgument.Fixed.leaf
#print axioms FrontierResearch.ExtraArgument.Fixed.splitNodes
#print axioms FrontierResearch.ExtraArgument.Fixed.smallProduct
#print axioms FrontierResearch.ExtraArgument.Fixed.smallSorted
#print axioms FrontierResearch.ExtraArgument.Fixed.prepareSmall
#print axioms FrontierResearch.ExtraArgument.Fixed.checkProduct
#print axioms FrontierResearch.ExtraArgument.Fixed.belowSeven
#print axioms FrontierResearch.ExtraArgument.Fixed.normalCase
#print axioms FrontierResearch.ExtraArgument.Fixed.belowEleven
#print axioms FrontierResearch.ExtraArgument.Fixed.reaches
#print axioms FrontierResearch.ExtraArgument.Fixed.baseSort
#print axioms FrontierResearch.ExtraArgument.Fixed.asE
#print axioms FrontierResearch.ExtraArgument.Fixed.ordinaryProduct
#print axioms FrontierResearch.ExtraArgument.Fixed.fromProduct
#print axioms FrontierResearch.ExtraArgument.Fixed.ordinaryIff
#print axioms FrontierResearch.ExtraArgument.Fixed.upgrade
#print axioms FrontierResearch.ExtraArgument.Fixed.criterion
#print axioms FrontierResearch.ExtraArgument.Fixed.direct
#print axioms FrontierResearch.ExtraArgument.Fixed.NF.frozen
#print axioms FrontierResearch.ExtraArgument.Fixed.NF.down
#print axioms FrontierResearch.ExtraArgument.Fixed.NonLam.ren
#print axioms FrontierResearch.ExtraArgument.Fixed.NF.ren
#print axioms FrontierResearch.ExtraArgument.Fixed.Passive.lifted
#print axioms FrontierResearch.ExtraArgument.Fixed.NonLam.sub
#print axioms FrontierResearch.ExtraArgument.Fixed.NF.sub
#print axioms FrontierResearch.ExtraArgument.Fixed.NF.inst
#print axioms FrontierResearch.ExtraArgument.Fixed.NF.retype
#print axioms FrontierResearch.ExtraArgument.Fixed.first
#print axioms FrontierResearch.ExtraArgument.Fixed.normalLast
#print axioms FrontierResearch.ExtraArgument.Fixed.sevenNF
#print axioms FrontierResearch.ExtraArgument.Fixed.sevenCheck
#print axioms FrontierResearch.ExtraArgument.Fixed.failure
#print axioms FrontierResearch.ExtraArgument.Fixed.earlier
#print axioms FrontierResearch.ExtraArgument.Fixed.inherited
#print axioms FrontierResearch.ExtraArgument.Fixed.gate
#print axioms FrontierResearch.ExtraArgument.Fixed.related
#print axioms FrontierResearch.ExtraArgument.Fixed.isProduct
#print axioms FrontierResearch.ExtraArgument.Fixed.inputs
#print axioms FrontierResearch.ExtraArgument.Fixed.alsoE
#print axioms FrontierResearch.ExtraArgument.Fixed.rightE
#print axioms FrontierResearch.ExtraArgument.Fixed.atLookup
#print axioms FrontierResearch.ExtraArgument.Fixed.position
#print axioms FrontierResearch.ExtraArgument.Fixed.arbitraryPosition
#print axioms FrontierResearch.ExtraArgument.Fixed.wants
#print axioms FrontierResearch.ExtraArgument.Fixed.lower
#print axioms FrontierResearch.ExtraArgument.Fixed.Prior.more
#print axioms FrontierResearch.ExtraArgument.Fixed.transfer
#print axioms FrontierResearch.ExtraArgument.Fixed.projection
#print axioms FrontierResearch.ExtraArgument.Fixed.liftAnswer
#print axioms FrontierResearch.ExtraArgument.Fixed.previous
#print axioms FrontierResearch.ExtraArgument.Fixed.Prepared.push
#print axioms FrontierResearch.ExtraArgument.Fixed.Prepared.extend
#print axioms FrontierResearch.ExtraArgument.Fixed.applyAny
#print axioms FrontierResearch.ExtraArgument.Fixed.restore
#print axioms FrontierResearch.ExtraArgument.Fixed.Returns.normalizes
#print axioms FrontierResearch.ExtraArgument.Fixed.unconditional
#print axioms FrontierResearch.ExtraArgument.Fixed.Returns.infer
#print axioms FrontierResearch.ExtraArgument.Fixed.covered
#print axioms FrontierResearch.ExtraArgument.Fixed.sevenReturns
#print axioms FrontierResearch.ExtraArgument.Fixed.good
#print axioms FrontierResearch.ExtraArgument.Fixed.firstFailure
#print axioms FrontierResearch.ExtraArgument.Fixed.Prior.answer
#print axioms FrontierResearch.ExtraArgument.Fixed.context
#print axioms FrontierResearch.ExtraArgument.Fixed.priorFailure
#print axioms FrontierResearch.ExtraArgument.Fixed.iffFailure
#print axioms FrontierResearch.ExtraArgument.Fixed.size
#print axioms FrontierResearch.ExtraArgument.Fixed.normal
#print axioms FrontierResearch.ExtraArgument.Fixed.step
#print axioms FrontierResearch.ExtraArgument.Fixed.unique
#print axioms FrontierResearch.ExtraArgument.Fixed.qBox
#print axioms FrontierResearch.ExtraArgument.Fixed.ordinaryStart
#print axioms FrontierResearch.ExtraArgument.Fixed.exactStart
#print axioms FrontierResearch.ExtraArgument.Fixed.startTyped
#print axioms FrontierResearch.ExtraArgument.Fixed.recover
#print axioms FrontierResearch.ExtraArgument.Fixed.sufficient
#print axioms FrontierResearch.ExtraArgument.Fixed.sevenCriterion
#print axioms FrontierResearch.ExtraArgument.Fixed.atTable
#print axioms FrontierResearch.ExtraArgument.Fixed.finite
#print axioms FrontierResearch.ExtraArgument.Fixed.transferNeed
#print axioms FrontierResearch.ExtraArgument.Fixed.sharpCriterion
#print axioms FrontierResearch.ExtraArgument.Fixed.sharpFailure
#print axioms FrontierResearch.ExtraArgument.Fixed.Prior.consIff
#print axioms FrontierResearch.ExtraArgument.Fixed.priorIff
#print axioms FrontierResearch.ExtraArgument.Fixed.fixedSharp
#print axioms FrontierResearch.ExtraArgument.Fixed.innerSize
#print axioms FrontierResearch.ExtraArgument.Fixed.innerNormal
#print axioms FrontierResearch.ExtraArgument.Fixed.callStep
#print axioms FrontierResearch.ExtraArgument.Fixed.callOrdinary
#print axioms FrontierResearch.ExtraArgument.Fixed.callExact
#print axioms FrontierResearch.ExtraArgument.Fixed.taggedWorks
#print axioms FrontierResearch.ExtraArgument.Fixed.packTagged
#print axioms FrontierResearch.ExtraArgument.Fixed.fromTagged
#print axioms FrontierResearch.ExtraArgument.Fixed.eraseTyping
#print axioms FrontierResearch.ExtraArgument.Fixed.inferThree
#print axioms FrontierResearch.ExtraArgument.Fixed.eraseSize
#print axioms FrontierResearch.ExtraArgument.Fixed.solveThree
#print axioms FrontierResearch.ExtraArgument.Fixed.eraseNF
#print axioms FrontierResearch.ExtraArgument.Fixed.eraseBodies
#print axioms FrontierResearch.ExtraArgument.Fixed.threeIff
#print axioms FrontierResearch.ExtraArgument.Fixed.firstThree
#print axioms FrontierResearch.ExtraArgument.Fixed.threeContext
