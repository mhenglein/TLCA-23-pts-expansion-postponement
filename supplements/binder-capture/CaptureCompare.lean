import CaptureWitness

/-! A positive comparison with no reachable representation.
Use head factorization to handle reducts other than the chosen head path. -/
namespace FrontierResearch.BinderCapture
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open ContextStep (sh)
open TwinStream (Head)
open NeutralReflect (Generated)

def Outside (m : Tm S) := ¬ ∃ n, Red m n ∧ Made n

theorem Outside.later (x : Outside m) (r : Red m n) : Outside n :=
  fun ⟨_, h, t⟩ => x ⟨_, r.trans h, t⟩

theorem Outside.notGenerated (x : Outside m) : ¬ Generated P Γ m :=
  fun h => x (generated h)

theorem Outside.noForm (x : Outside m) : ¬ PrincipalSupply.WN m :=
  fun ⟨_, r, t⟩ => x ⟨_, r, .normal t⟩

theorem Outside.follow (z : Outside (B.inst a)) (h : Head m (pi A B)) (u : Made a) :
    Outside m := by
  rintro ⟨v, l, t⟩
  obtain ⟨_, y, q⟩ := ((Conv.red l).symm.trans (.red h.red)).join
  obtain ⟨_, _, rfl, _, _⟩ := q.pi_inv
  obtain ⟨_, _, j⟩ := HeadFrame.readyOf (WeakHead.standard y)
  obtain ⟨_, _, eq, _, w⟩ := (h.factor (l.trans j.red)).pi_inv
  cases eq
  exact z ⟨_, w.sub _, t.follow j u⟩

theorem Outside.function (z : Outside (app f a)) (u : Made a) : Outside f :=
  fun ⟨_, l, g⟩ => z ⟨_, .app l .refl, .app g u⟩

open Loop Delay PredicateBinder
open NormalTelescope (starRules)
open Delay (P)

def probe := predicate () Loop.s (PredicateBinder.family () Loop.s (var 0)) witness

theorem data : PairData Delay.P () probe (delay Loop.s witness) witness :=
  direct starRules top (Has.start top) typed (.red .refl)

theorem notCall : Outside (app probe (after ())) := by
  apply Outside.follow (a := Loop.s) _ data.exposes (Made.normal .sort)
  rw [inst_ren_succ]
  exact outside

theorem notProbe : Outside probe :=
  notCall.function (Made.normal (normal ()).2.1)

end FrontierResearch.BinderCapture
