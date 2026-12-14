import NeutralLoss
import ShortContext

/-! Consequences for a closed failed declaration. -/
namespace FrontierResearch.NeutralReflect
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open NormalTelescope (Rules ClosedSpecializes system)
open ContextStep (sh)
open ClosedReturn (Lost)
open PrincipalSupply (WN Weak)
open TwoActual (Six)
open FixedRegularity (Failure)
open SortArgument (five)
variable {e : S} {W I J : Tm S} {lo : Nat}

theorem impossible (r : Rules P e) (u : Failure P e [] W I J)
    (p : Red W (pi (sort e) B)) : Lost P [] (B.inst (sort e)) := by
  intro V l t y
  have h := SortArgument.applyAtSort r.toRules u.domain p
  have b := Has.reduce rfl h (l.ren Nat.succ)
  have a := (valid b).sorts r.ax
  exact u.bad ⟨_, .abs (.wk b a) (.prod a (.wk (.wk y u.domain) a) (r.left _))⟩

theorem domains (u : Failure P e [] W I J) (p : Red W (pi A B)) : Red A (sort e) := by
  have c := Uniqueness.piParts ((Conv.red p).symm.trans (.red u.expose))
  exact NF.sort.down c.1

theorem returns (r : Rules P e) (u : Failure P e [] W I J)
    (p : Red W (pi A B)) : Lost P [] (B.inst (sort e)) :=
  impossible r u (p.trans (.pi (domains u p) .refl))

theorem products (r : Rules P e) (u : Failure P e [] W I J)
    (p : Red W (pi A B)) : Lost P [] (pi A B) := by
  intro V l t y
  obtain ⟨X, Y, rfl, _, q⟩ := l.pi_inv
  obtain ⟨_, _, _, b, _⟩ := Pair.form y
  have a := (valid u.domain).sorts r.ax
  have n : SortWitness.NoPi (sort e) := by intro _ _ k; cases k.fromSort
  obtain ⟨_, z, w⟩ := NeutralSubst.substitute n a (.red (domains u (p.trans l))) b a
  cases z.fromSort
  exact returns r u p (q.sub (single _)) _ w

theorem failureD (r : Rules P e) (u : Failure P e [] W I J) :
    D P [W] (five e) (pi (sort e) (sh (sh J))) := by
  have y := Subject.reduction (Subject.sound u.precursor) u.result.red
  have h := SortArgument.applyAtSort r.toRules u.domain u.expose
  rw [sh, inst_ren_succ] at h
  have a := (valid h).sorts r.ax
  exact .abs (.wk (Subject.sound h) (Subject.sound a))
    (.prod (Subject.sound a) (.wk (.wk y (Subject.sound u.domain)) (Subject.sound a)) (r.rule _))

/-- This certificate excludes all generators and all applications of
weakly normalizing operands throughout a reduction cone. -/
def Outside (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  ∀ ⦃V⦄, Red m V → ¬ Generated P Γ V ∧ ¬ ReachesShallow V

theorem outside (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (d : D P Γ m (sort s)) (x : ¬ Generated P Γ m) : Outside P Γ m := by
  intro V l
  have u : ¬ Generated P Γ V := fun g => x (g.before l)
  exact ⟨u, fun v => u (reached r test c v (Subject.reduction d l)).1⟩

theorem blocked (r : Rules P e) (test : ClosedSpecializes P e) (u : Failure P e [] W I J) :
    Outside P [] W := by
  apply outside r test ⟨_, _, empty P⟩ (Subject.sound u.domain)
  intro g
  have b : Built P [W] := .cons .nil u.domain g
  have n : NF (five e) := .lam .sort (.app .var .sort (by intro _ _ k; cases k))
  obtain ⟨_, y, _⟩ := ((b.covered r test).answer r test n (failureD r u)).matched
  exact u.bad ⟨_, y⟩

theorem lostOutside (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (d : D P Γ m (sort s)) (x : Lost P Γ m) : Outside P Γ m :=
  outside r test c d (fun g => TwoActual.noSort.mp x (g.sort r test c))

theorem after (r : Rules P e) (test : ClosedSpecializes P e) (u : Failure P e [] W I J)
    (p : Red W (pi A B)) : Outside P [] (B.inst (sort e)) := by
  have y := Subject.reduction (Subject.sound u.domain) (p.trans (.pi (domains u p) .refl))
  obtain ⟨_, b⟩ := codomain y
  exact lostOutside r test ⟨_, _, empty P⟩ (instantiate b (.ax r.ax)) (returns r u p)

/-- A single closed declaration with all the negative conclusions at once. -/
def Boundary (P : Spec S) (e : S) :=
  ∃ W I J, Failure P e [] W I J ∧ Outside P [] W ∧ Lost P [] J ∧ Outside P [] J ∧
    ∀ ⦃A B⦄, Red W (pi A B) → Red A (sort e) ∧ Lost P [] (pi A B) ∧
      Lost P [] (B.inst (sort e)) ∧ Outside P [] (B.inst (sort e))

theorem boundary (r : Rules P e) (s : Six P e lo) (h : ¬ SortArgument.Small P e) :
    Boundary P e := by
  have k : ClosedSpecializes P e := (TwoActual.sixth r lo).mpr s
  obtain ⟨W, I, J, u⟩ := ShortContext.closedFailure r.toRules h
  have l : Lost P [] ((PairWitness.up J).inst (sort e)) := impossible r u u.expose
  rw [PairWitness.up, inst_ren_succ] at l
  have d := Subject.reduction (Subject.sound u.precursor) u.result.red
  exact ⟨_, _, _, u, blocked r k u, l, lostOutside r k ⟨_, _, empty P⟩ d l,
    fun {_ _} p => ⟨domains u p, products r u p, returns r u p, after r k u p⟩⟩

theorem rejects (r : Rules P e) (w : Boundary P e) : ¬ EP P := by
  obtain ⟨_, _, _, u, _⟩ := w
  intro h
  obtain ⟨_, _, x⟩ := Repair.drop (h _ _ _ (failureD r u))
  exact u.bad ⟨_, x⟩

theorem universal (s : Six system none lo) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Boundary system none := by
  exact ⟨fun n => boundary NormalTelescope.rules s (fun g =>
    n (HeadCall.universal.mpr (NormalTelescope.pullBack
      (SortArgument.calls NormalTelescope.rules.toRules g)))),
    fun w h => rejects NormalTelescope.rules w (NormalTelescope.systemEP h)⟩

theorem single (s : Six Delay.P () lo) : (¬ EP Delay.P) ↔ Boundary Delay.P () :=
  ⟨fun n => boundary NormalTelescope.starRules s (fun g => n (SortArgument.singleSmall.mpr g)),
    rejects NormalTelescope.starRules⟩

end FrontierResearch.NeutralReflect
