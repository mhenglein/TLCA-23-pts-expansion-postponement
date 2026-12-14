import FrontierResearch.NormalLossEdge

namespace FrontierResearch.NormalLoss
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Rules Tel Supply dummy wrap dummySort)
open NormalReturn (arr arrRen)
open ClosedReturn (Lost)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p q s t : S}
  {A Y T W E f g b c a d m n : Tm S} {σ τ : Nat → Tm S} {i j k l : Nat}

open PrefixCalls (Walk)

theorem throughTerm (m : Tm S) (p : ∀ i, Walk k (σ i) (τ i)) :
    Walk k (m.sub σ) (m.sub τ) := by
  have up {k : Nat} {σ τ : Nat → Tm S} (p : ∀ i, Walk k (σ i) (τ i)) :
      ∀ i, Walk (k+1) (lift σ i) (lift τ i) := by
    rintro (_|i)
    · exact .nil
    · exact PrincipalSupply.up (p i)
  induction m generalizing k σ τ with
  | var i => exact p i
  | sort => exact .nil
  | app _ _ j l => exact (j p).app (l p)
  | lam _ _ j l => exact (j p).lam (l (up p))
  | pi _ _ j l => exact (j p).pi (l (up p))

theorem unwrap (e : S) (a b : Tm S) :
    Walk 0 (b.inst (app (wrap e a) (sort e))) (b.inst a) := by
  apply throughTerm
  rintro (_|i)
  · have h := Walk.atRoot (.nil (m := sort e)) (fun r => r.fromSort) (sh a) (sort e)
    rw [inst_ren_succ] at h
    exact h
  · exact .nil

def use (e : S) : Nat → Tm S
  | 0 => app (var 0) (sort e)
  | i+1 => var (i+1)

def change (e : S) (E : Tm S) := E.sub (use e)

theorem useNormal (b : NF E) (e : S) : NF (change e E) := by
  apply b.sub
  rintro (_ | i)
  · exact ⟨.app .var .sort (by intro _ _ h; cases h), by intro _ _ h; cases h⟩
  · exact ⟨.var, by intro _ _ h; cases h⟩

theorem useTyped (r : Rules P e) (d : R P Γ A (sort s))
    (t : R P (A :: Γ) E (sort q)) : R P (dummy e A :: Γ) (change e E) (sort q) := by
  have y := dummySort r d
  have w := (valid d).extend y
  have j := Has.start y
  change R P _ _ ((arr (sort e) A).ren Nat.succ) at j
  rw [arrRen] at j
  have a := Has.app j (w.sorts r.ax)
  rw [inst_ren_succ] at a
  have h : MapTo P .only (A :: Γ) (dummy e A :: Γ) (use e) := by
    refine ⟨w, ?_⟩
    intro i T l
    have g (Y : Tm S) : (sh Y).sub (use e) = sh Y := by
      rw [sh, sub_ren, ren_as_sub]
      rfl
    cases l with
    | zero => rw [g]; exact a
    | succ l => rw [g]; exact w.vars (.succ l)
  exact transport t h

theorem commute (e : S) (E : Tm S) (σ : Nat → Tm S) :
    (change e E).sub (lift σ) = change e (E.sub (lift σ)) := by
  unfold change
  rw [sub_sub, sub_sub]
  apply congrArg (fun f => E.sub f)
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change sh (σ i) = (sh (σ i)).sub (use e)
    rw [sh, sub_ren, ren_as_sub]
    rfl

theorem eliminate (e : S) (E a : Tm S) :
    (change e E).inst a = E.inst (app a (sort e)) := by
  rw [change, inst, sub_sub]
  apply congrArg (fun f => E.sub f)
  funext i
  cases i <;> rfl

def prepend (e : S) (a : Tm S) (σ : Nat → Tm S) : Nat → Tm S
  | 0 => wrap e a
  | i+1 => σ i

theorem pull (l : Lost P [] ((E.sub (lift σ)).inst a)) (e : S) :
    Lost P [] ((change e E).sub (prepend e a σ)) := by
  rw [← NormalTelescope.finish, commute, eliminate, TwoActual.noSort]
  exact fun h => TwoActual.noSort.mp l (PrincipalSupply.project (unwrap e a _) h)

theorem extend (r : Rules P e) (d : Supply P Z [] σ)
    (t : R P [] a Y) (y : R P [] Y (sort q)) (n : NF a) (c : Conv Y (A.sub σ)) :
    Supply P (dummy e A :: Z) [] (prepend e a σ) := by
  refine ⟨Tel.nil.valid, ?_, ?_⟩
  · rintro (_|i) l
    · exact .lam .sort (n.ren _)
    · exact d.nf i (Nat.lt_of_succ_lt_succ l)
  intro i T h
  cases h with
  | zero =>
    rw [sub_ren]
    change ∃ W, R P [] (wrap e a) W ∧ Conv W ((dummy e A).sub σ)
    refine ⟨dummy e Y, .abs (.wk t (.ax r.ax)) (dummySort r y), ?_⟩
    rw [dummy, dummy, NormalTelescope.arrSub]
    obtain ⟨_, k, l⟩ := c.join
    exact (Conv.red (.pi .refl (k.ren _))).trans (.symm (.red (.pi .refl (l.ren _))))
  | succ h =>
    rw [sub_ren]
    exact d.get h

end FrontierResearch.NormalLoss
