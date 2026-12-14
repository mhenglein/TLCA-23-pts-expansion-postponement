import SoleRedexFixed

namespace FrontierResearch.SoleRedex
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
open Erasing (One)
universe u
variable {S : Type u} {P : Spec S} {e : S} {Γ : List (Tm S)}
  {X Y b c m n a U W B : Tm S}

/-- One occurrence of (λv:A.v) h with h a variable and A normal.
    Siblings are normal. No surrounding application is itself a redex. -/
inductive Erase : Tm S → Tm S → Prop where
  | root {A : Tm S} {i} : NF A → Erase (app (lam A (var 0)) (var i)) (var i)
  | left {f g a : Tm S} : Erase f g → NonLam f → NF a → Erase (app f a) (app g a)
  | arg {f b c : Tm S} : NF f → NonLam f → Erase b c → Erase (app f b) (app f c)
  | ann {X Y b : Tm S} : Erase X Y → NF b → Erase (lam X b) (lam Y b)
  | body {X b c : Tm S} : NF X → Erase b c → Erase (lam X b) (lam X c)
  | cod {X b c : Tm S} : NF X → Erase b c → Erase (pi X b) (pi X c)

theorem Erase.one (h : Erase m n) : One m n := by
  induction h with
  | root => exact .beta
  | left _ _ _ i => exact .funPos i
  | arg _ _ _ i => exact .arg i
  | ann _ _ i => exact .ann i
  | body _ _ i => exact .body i
  | cod _ _ i => exact .cod i

theorem Erase.unique (h : Erase m n) (v : One m a) : a = n := by
  induction h generalizing a with
  | root x =>
    cases v with
    | beta => rfl
    | funPos t => exact (ActualIdentity.noStep (.lam x .var) t).elim
    | arg t => cases t
  | left _ z x i =>
    cases v with
    | beta => exact (z rfl).elim
    | funPos t => rw [i t]
    | arg t => exact (ActualIdentity.noStep x t).elim
  | arg x z _ i =>
    cases v with
    | beta => exact (z rfl).elim
    | funPos t => exact (ActualIdentity.noStep x t).elim
    | arg t => rw [i t]
  | ann _ x i =>
    cases v with
    | ann t => rw [i t]
    | body t => exact (ActualIdentity.noStep x t).elim
  | body x _ i =>
    cases v with
    | ann t => exact (ActualIdentity.noStep x t).elim
    | body t => rw [i t]
  | cod x _ i =>
    cases v with
    | dom t => exact (ActualIdentity.noStep x t).elim
    | cod t => rw [i t]

theorem Erase.parallel (h : Erase m n) : Par m n := by
  induction h with
  | root => exact .beta .var .var
  | left _ _ _ i => exact .app i (.id _)
  | arg _ _ _ i => exact .app (.id _) i
  | ann _ _ i => exact .lam i (.id _)
  | body _ _ i => exact .lam (.id _) i
  | cod _ _ i => exact .pi (.id _) i

theorem Erase.complete (h : Erase m n) (f : NF n) : dev m = n :=
  f.frozen h.parallel.triangle.red

theorem Erase.only (h : Erase m n) (f : NF n) (j : Red m a) : a = m ∨ a = n := by
  refine Erasing.iterate (G := fun v => v = m ∨ v = n) ?_ j (.inl rfl)
  intro u v k w
  rcases w with rfl | rfl
  · exact .inr (h.unique k)
  · exact (ActualIdentity.noStep f k).elim

namespace Fixed
open ClosedReturn (H identity)
open NormalTelescope (Rules prod dummy dummySort dummyApply closeProd)
open SingleChange (tag)
open NormalIdentity (wrap)
open HeadCall (CanType)

def useId (e : S) (B : Tm S) :=
  app (wrap (sh (dummy e B)) (var 0)) (sort e)

def withId (e : S) (B : Tm S) := tag e (sh B) (useId e B)
def initialDomain (e : S) (B : Tm S) := prod (scope e B) (withId e B)

theorem Input.idTagged (v : Input P e B W) (r : Rules P e) :
    R P (scope e B) (withId e B) (sort e) := by
  have a := dummySort r v.typed
  have t := NormalIdentity.identity r.toRules (.wk a a) (.start a) .refl
  exact SingleChange.oldTag r (.wk v.typed a) (dummyApply t r)

theorem Input.idStart (v : Input P e B W) (r : Rules P e) :
    R P [] (initialDomain e B) (sort e) :=
  closeProd r (v.src r) (v.idTagged r)

/-- Under k and d the identity's annotation is the declaration of h,
    shifted through the three binders h, k, d. -/
theorem Input.erase (v : Input P e B W) (r : Rules P e) :
    Erase (initialDomain e B) (finish e B) := by
  have a : NF (dummy e B) := .pi .sort (v.normal.ren _)
  exact .cod (ClosedReturn.fixed r).1 (.cod a
    (.cod (NormalTelescope.checkNF e (v.normal.ren _))
      (.arg .var (by intro _ _ eq; cases eq)
        (.body .sort (.left (.root (((a.ren Nat.succ).ren Nat.succ).ren (under Nat.succ)))
          (by intro _ _ eq; cases eq) .sort)))))

theorem Input.idInstance (v : Input P e B W) (r : Rules P e) :
    R P [W] ((withId e B).sub (args e)) (sort e) := by
  obtain ⟨J, l, k⟩ := v.agrees.join
  have x : R P [] (B.inst (identity e)) (sort e) :=
    instantiate v.typed (ClosedReturn.fixed r).2.2.2
  have t := NormalIdentity.identity r.toRules (.wk (dummySort r x) v.domain)
    (.reduce rfl (.start v.domain) (l.ren Nat.succ)) (k.ren Nat.succ)
  have j := SingleChange.oldTag r (.wk x v.domain) (dummyApply t r)
  rw [withId, ActualIdentity.tagSub, args, sh, sub_ren_succ]
  unfold useId wrap sh
  rw [sub, sub, sub, sub, sub, sub_ren_succ, dummy, NormalTelescope.arrSub]
  exact j

theorem Input.idSource (v : Input P e B W) (r : Rules P e) :
    ∃ T, R P [W] (lam (initialDomain e B) (spine e)) T ∧ R P [W] T (sort e) :=
  write (E := withId e B) (Z := scope e B) r (v.idStart r) (v.supply r)
    ⟨_, _, .refl, v.idInstance r⟩

end Fixed
end FrontierResearch.SoleRedex
