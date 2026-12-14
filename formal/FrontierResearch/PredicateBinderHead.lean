import FrontierResearch.PredicateBinderTyping

namespace FrontierResearch.PredicateBinder
open Tm Regular
open NormalTelescope (Rules dummy)
open ActualIdentity (ident)
open TwinStream (Head)
universe u
variable {S : Type u} {P : Spec S} {e : S} {A C X F f a : Tm S} {σ : Nat → Tm S} {p₀ r : Tm S}

theorem unshift (X a : Tm S) : (X.ren Nat.succ).sub (single a) = X := inst_ren_succ X a

theorem deferred (e : S) (A F a : Tm S) :
    Head (applyTo (before e) A F a) (app F (delay A a)) := by
  refine .cons (.left (.left .root)) (.cons (.left .root) (.cons .root ?_))
  simp only [inst, sub, delay, ident, lift, single, ren, unshift, sub_ren_succ]
  exact .nil

theorem immediate (e : S) (A F a : Tm S) :
    Head (applyTo (after e) A F a) (app F a) := by
  refine .cons (.left (.left .root)) (.cons (.left .root) (.cons .root ?_))
  simp only [inst, sub, lift, single, ren, unshift]
  exact .nil

theorem headDummy (e : S) (A C a : Tm S) :
    Head (app (lam A (dummy e C)) a) (dummy e (C.inst a)) := by
  refine .cons .root ?_
  rw [inst, dummy, NormalTelescope.arrSub]
  exact .nil

theorem applySub (f A F a : Tm S) (σ : Nat → Tm S) :
    (applyTo f A F a).sub σ = applyTo (f.sub σ) (A.sub σ) (F.sub σ) (a.sub σ) := rfl

theorem abstract (e : S) (p₀ : Tm S) (x : R P [base e] p₀ (sort e)) (r : Rules P e) :
    R P [] (lam (base e) p₀) (testTy e) :=
  .abs x (testSort r)

end FrontierResearch.PredicateBinder
