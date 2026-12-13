import FrontierResearch.ExtraArgument.Early.Stages

namespace FrontierResearch.ExtraArgument.Early
open Tm Regular
open PairWitness (up Answer call)
open Literal (Env Means table W B)
open PairWitness.Controls (Q E spec e q S)
universe u
section
variable {I : Type u} {P : Spec I} {Γ : List (Tm I)} {s p q : I} {w U A F C : Tm I}

private theorem pullSort (r : Red (C.inst (var 0)) (sort s)) : Red C (sort s) := by
  have a : Red (C.ren Nat.pred) (sort s) := by
    have eq : (fun i => (var (Nat.pred i) : Tm I)) = single (var 0) := by
      funext i; cases i <;> rfl
    rw [ren_as_sub, eq]
    exact r
  obtain ⟨D,h,e⟩ := a.preserve
    (Q := fun m => ∃ b, Red C b ∧ m = b.ren Nat.pred) (by
      rintro _ _ ⟨b,t,rfl⟩ g
      obtain ⟨_, l, rfl⟩ := Subject.pull b _ g
      exact ⟨_, t.trans l.red, rfl⟩) ⟨_, .refl, rfl⟩
  cases D <;> cases e
  exact h

/-- Retype a single final variable argument at any convertible declaration.
    F is completely arbitrary. No functionality or common R-sorted domain
    is needed. -/
theorem changeArgument (a : R P Γ A (sort p)) (u : R P Γ U (sort q)) (c : Conv A U)
    (d : R P (A :: Γ) (app (up F) (var 0)) (sort s)) :
    R P (U :: Γ) (app (up F) (var 0)) (sort s) := by
  obtain ⟨L,T,f,x,h⟩ := Pair.appInv d
  have r := Pair.varInv x .zero
  have t := Has.reduce rfl f (Red.pi .refl (pullSort h))
  have b := Thin.drop (valid a) t (Red.refl (t := up F))
  unfold up at b r
  rw [Thin.lower, ren] at b
  have y := r.ren Nat.pred
  rw [Thin.lower] at y
  obtain ⟨_, z, v⟩ := ((Conv.red y).symm.trans c).join
  exact .app (B := sort s) (.wk (.reduce rfl b (.pi z .refl)) u)
    (.reduce rfl (.start u) (v.ren _))

def result (F : Tm I) := app (up F) (var 0)

theorem early (t : R P Γ w (sort s)) (u : R P Γ U (sort q))
    (h : Red w (pi A (result F))) (c : Conv A U) :
    R P (PairWitness.ctx Γ w U) call (up (result F)) := by
  obtain ⟨_, a, b⟩ := c.join
  have f : R P (PairWitness.ctx Γ w U) (var 0) (up (up w)) := .start (.wk t u)
  have x : R P (PairWitness.ctx Γ w U) (var 1) (up (up U)) := .wk (.start u) (.wk t u)
  have l := h.trans (.pi a .refl)
  have d := Has.app (.reduce rfl f ((l.ren Nat.succ).ren Nat.succ))
    (.reduce rfl x ((b.ren Nat.succ).ren Nat.succ))
  have eq : (((result F).ren (under Nat.succ)).ren (under Nat.succ)).inst (var 1) =
      up (result F) := by
    unfold inst up
    rw [sub_ren, sub_ren, ren_as_sub (result F) Nat.succ]
    congr 1
    funext i
    cases i <;> rfl
  rw [← eq]
  exact d

theorem covered {t : I} (v : R P Γ w (sort s)) (u : R P Γ U (sort q))
    (a : R P Γ A (sort p)) (h : Red w (pi A (result F))) (c : Conv A U)
    (d : R P (A :: Γ) (result F) (sort t)) :
    R P (PairWitness.ctx Γ w U) call (up (result F)) ∧
    R P (PairWitness.ctx Γ w U) (up (result F)) (sort t) :=
  ⟨early v u h c, .wk (changeArgument a u c d) (.wk v u)⟩

end

variable {φ : Env}

private theorem plug (g : Means table φ) :
    MapTo Q .only ((base φ).map (Guard.changeSort PairWitness.old)) Literal.ctx
      (single Literal.action) := by
  have eq : Guard.changeSort PairWitness.old (Literal.read φ Literal.handler) =
      Literal.actionTy := by
    unfold Literal.handler Literal.pow Literal.arr Literal.node up
    simp only [ren, Nat.succ_eq_add_one, Literal.read, Literal.s, g.star]
    rfl
  refine ⟨valid Literal.actionTyped, ?_⟩
  intro i A l
  change Lookup [_] i A at l
  cases l with
  | zero => rw [← inst, inst_ren_succ, eq]; exact Literal.actionTyped
  | succ l => cases l

theorem allR (g : Means table φ) (i : Nat) : R Q Literal.ctx (W φ i) E :=
  transport (PairWitness.embed () (rawTyped g i)) (plug g)

theorem familyR (g : Means table φ) (i : Nat) :
    R Q (W φ (i+1) :: Literal.ctx) (result (B φ (i+1))) E := by
  have k := transport (PairWitness.embed () (bodyTyped g i))
    (Regular.extend (plug g) (A := Guard.changeSort PairWitness.old (raw φ 1 (i+1))) (allR g _))
  simp only [Guard.changeSort, up, Guard.renames, sub, sub_ren_succ, lift] at k
  exact k

def product (φ : Env) (i : Nat) := pi (W φ (i+1)) (result (B φ (i+1)))

theorem both (g : Means table φ) (i : Nat) :
    R Q Literal.ctx (product φ i) E ∧ R Q Literal.ctx (product φ i) (sort q) :=
  ⟨.prod (allR g _) (familyR g _) spec.self, .prod (allR g _) (familyR g _) spec.other⟩

theorem actual (g : Means table φ) (i : Nat) {U : Literal.T} {p : S}
    (u : R Q Literal.ctx U (sort p)) (c : Conv (W φ (i+1)) U) :
    R Q (PairWitness.ctx Literal.ctx (W φ i) U) call (up (result (B φ (i+1)))) ∧
    R Q (PairWitness.ctx Literal.ctx (W φ i) U) (up (result (B φ (i+1)))) E :=
  covered (allR g _) u (allR g _) (Literal.expose g i) c (familyR g i)

theorem testPasses (g : Means table φ) (i : Nat) {U : Literal.T} {p : S}
    (u : R Q Literal.ctx U (sort p)) (c : Conv (W φ (i+1)) U) :
    Answer Q Literal.ctx (W φ i) U ∧ Answer Q Literal.ctx (product φ i) U := by
  obtain ⟨v, t⟩ := actual g i u c
  obtain ⟨k, l⟩ := covered (both g i).1 u (allR g _) (.refl (t := product φ i)) c (familyR g i)
  exact ⟨⟨_, e, v, t⟩, ⟨_, e, k, l⟩⟩

end FrontierResearch.ExtraArgument.Early
