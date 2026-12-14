import CaptureAvoid
import PersistentSorting

/-! Insert an extra identity argument at every call in a fixed term.
The additional binders record dependence on the fresh type variable. -/
namespace FrontierResearch.BinderCapture
open Tm Regular Loop Delay
open ExtraArgument.Fixed (NF NonLam)
open PrincipalSupply (WN)
open ContextStep (sh)
open NormalTelescope (starRules)
open Delay (P)

def tag (i : Nat) : Term → Term
  | var j => var j
  | sort x => sort x
  | pi A B => pi (tag i A) (pi (mark (i+1)) (sh (tag (i+1) B)))
  | lam A b => lam (tag i A) (lam (mark (i+1)) (sh (tag (i+1) b)))
  | app f a => app (app (tag i f) (tag i a)) (token i)

theorem tagged (i : Nat) (m : Term) : Tagged i (tag i m) := by
  induction m generalizing i with
  | var => exact .var
  | sort => exact .sort
  | pi _ _ h k => exact .pi (h _) (.pi (.pi .var .var) ((k (i+1)).ren Nat.succ))
  | lam _ _ h k =>
    exact .lam (.inr (.inr ⟨_, rfl⟩)) (h _)
      (.lam (.inr (.inl rfl)) (.pi .var .var) ((k (i+1)).ren Nat.succ))
  | app _ _ h k => exact .app (.app (h _) (k _)) (.lam (.inl rfl) .var .var)

def bad := app (app (tag 0 PersistentSorting.Seed.allTypes) (var 0)) (token 0)

theorem marked : Tagged 0 bad :=
  .app (.app (tagged _ _) .var) (.lam (.inl rfl) .var .var)

theorem top : R P [] s s := .ax trivial

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
theorem certified : R P [s] bad (var 0) :=
  Certify.sound (k := 70) ((valid top).extend top) rfl

end FrontierResearch.BinderCapture
