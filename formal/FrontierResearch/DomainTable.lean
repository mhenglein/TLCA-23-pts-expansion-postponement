import FrontierResearch.NormalDomain
import FrontierResearch.PairWitness.Finite

namespace FrontierResearch.DomainTable
open Tm Regular RuleRoute FamilyRoute NormalDomain
universe u
variable {S : Type u} {P : Spec S} {p q i e : S}

/-- A column is only needed at sorts from which some active sort is reachable. -/
structure Column (P : Spec S) (e : S) : Prop where
  ax : P.ax e e
  rule : ∀ ⦃p⦄, ¬ Inert P p → P.rule p e e

private theorem right (c : PairedSort.Path P p q i) : Reach P q i := by
  induction c with
  | stop => exact .refl _ _
  | left _ _ r _ _ _ ih => exact Reach.trans ⟨_, .dom .nil r⟩ ih
  | right _ _ r _ _ _ ih => exact Reach.trans ⟨_, .cod .nil r⟩ ih

theorem condition (h : Column P e) : Condition P := by
  intro p q s t i _ path active r
  have a : ¬ Inert P q :=
    fun f => active fun _ v => f ((right path).trans v)
  have b : ¬ Inert P t :=
    fun f => a fun _ v => f ((show Reach P t q from ⟨_,.cod .nil r⟩).trans v)
  exact .inr ⟨_, _, _, _, h.ax, h.rule b, h.rule a⟩

/-- The same argument as ProductHead.move, with the two particular
    entries it uses. No universal column is assumed here. -/
private theorem twoEntries (test : ProductHead.Test P) (ax : P.ax e e)
    (l : P.rule p e e) (r : P.rule q e e) {Γ} {A B X : Tm S} {s}
    (a : R P Γ A (sort p)) (b : R P (A :: Γ) B (sort q))
    (x : R P Γ X (sort s)) (c : Conv A X) :
    ∃ C t, Red B C ∧ R P (X :: Γ) C (sort t) := by
  let L := A.ren Nat.succ
  let D := B.ren (under Nat.succ)
  have d : R P (L :: X :: Γ) D (sort q) := below b x
  have z : R P (L :: X :: Γ) (sort e) (sort e) := (valid d).sorts ax
  have m : R P (L :: X :: Γ) (pi D (sort e)) (sort e) := .prod d (.wk z d) r
  have v : R P (X :: Γ) (pi L (sort e)) (sort e) := .prod (.wk a x) z l
  obtain ⟨_, left, right⟩ := c.join
  have k : R P (X :: Γ) (app (lam L (pi D (sort e))) (var 0)) (sort e) :=
    .app (B := sort e) (.reduce rfl (.abs m v) (.pi (left.ren Nat.succ) .refl))
      (.reduce rfl (.start x) (right.ren Nat.succ))
  have step := Red.beta (A := L) (b := pi D (sort e)) (a := var 0)
  change Red _ (pi (D.inst (var 0)) (sort e)) at step
  obtain ⟨_, _, _, path, body⟩ := test k step
  obtain ⟨_, _, eq, dom, _⟩ := (ProductHead.belowRoot path).pi_inv
  cases eq
  change Red (D.inst (var 0)) _ at dom
  rw [show D.inst (var 0) = B from ContextStep.cancel B] at dom
  obtain ⟨_, w⟩ := ProductHead.previous body
  exact ⟨_, _, dom, w⟩

theorem move (h : Column P e) (test : ProductHead.Test P) : ProductHead.Move P := by
  intro Γ A B X p q s a b x c
  by_cases i : Inert P p
  · have d := (bare (Subject.sound a) i).down c.symm
    have g : MapTo P .only (A :: Γ) (X :: Γ) var := by
      refine ⟨(valid x).extend x, ?_⟩
      intro j T k
      rw [sub_id]
      cases k with
      | zero => exact .reduce rfl (.start x) (d.ren _)
      | succ l => exact .wk ((valid x).vars l) x
    exact ⟨_, q, .refl, by simpa only [sub_id] using transport b g⟩
  by_cases j : Inert P q
  · have z := Subject.sound x
    have g : MapTo P .ordinary (A :: Γ) (X :: Γ) var := by
      refine ⟨(valid z).extend z, ?_⟩
      intro k T l
      rw [sub_id]
      cases l with
      | zero => exact .conv rfl (.start z) (.wk (Subject.sound a) z) (Spines.convRen c.symm _)
      | succ r => exact .wk ((valid z).vars r) z
    have d := Subject.sound b
    refine ⟨_, q, .refl, (bare d j).restore ((valid x).extend x) ?_⟩
    simpa only [sub_id] using transport d g
  exact twoEntries test h.ax (h.rule i) (h.rule j) a b x c

theorem pair (h : Column P e) : EP P ↔ Pair.Test P := criterion (condition h)

theorem body (h : Column P e) : EP P ↔ ProductHead.Test P :=
  ⟨fun ep => ProductHead.forget (ProductHead.necessary ep),
    fun t => (pair h).mpr (HeadPair.pair t (move h t))⟩

theorem sorted (h : Column P e) : EP P ↔ ProductHead.Sorted P :=
  ⟨ProductHead.necessary, fun t => (body h).mpr (ProductHead.forget t)⟩

theorem call (h : Column P e) : EP P ↔ HeadCall.Test P :=
  ⟨fun ep => HeadCall.forget (HeadCall.necessary ep),
    fun t => (body h).mpr (HeadCall.body t)⟩

open PairWitness (column old testSort)

/-- The fresh sort r in C047 has no column entry. It has no outgoing
    product edge and no product accepts its unique axiom target. -/
theorem extended (P : Spec S) (e : S) :
    Column (PairWitness.extend (column P e) e) (old e) := by
  have dead : ∀ {a b}, ¬ (PairWitness.extend (column P e) e).rule a b testSort := by
    rintro (_ | (_ | x)) (_ | (_ | y)) h <;> cases h
  refine ⟨.inr ⟨rfl,rfl⟩, ?_⟩
  rintro (_ | (_ | p)) n
  · apply False.elim
    apply n
    intro t path
    obtain ⟨_, w⟩ := path
    have eq : t = testSort := by
      induction w with
      | nil => rfl
      | dom _ r ih | cod _ r ih =>
        rw [ih] at r
        exact (dead r).elim
    subst t
    rintro ⟨x, y, z, a, b⟩
    cases y with
    | none =>
      rcases x with _ | (_ | x) <;> rcases z with _ | (_ | z) <;> cases b
    | some => cases a
  · exact ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

end FrontierResearch.DomainTable
