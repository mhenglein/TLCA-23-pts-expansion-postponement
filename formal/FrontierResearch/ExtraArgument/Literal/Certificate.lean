import FrontierResearch.ExtraArgument.Literal.Check

namespace FrontierResearch.ExtraArgument.Literal
open Tm Regular
open Delay (P)

def algOut := allZ (pi (L (var 3) (var 2)) (pi (M (var 4) (var 3) (var 0))
  (pow (a2 (var 7) (pull (var 1)) (pull (var 0))))))
def omOut := allZ (pi (L (var 3) (var 2)) (pi (M (var 4) (var 3) (var 0))
  (pow (a2 (funP (J (var 1) (var 0))) (pull (var 1)) (pull (var 0))))))
def table : Table :=
  [(def1, s), (def2, pow U), (def3, pi (F U U') def1),
   (def4, pi (F U U') (pi (F' U U' (var 0)) algOut)),
   (def5, def1), (def6, omOut), (def7, L U U'), (def8, M U U' delta)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
theorem tableOK : build abbreviations = some table := by rfl

def resultH (B : Term) := allX (pi (uTy (var 1) delta delta')
  (pi (vTy (var 1) delta delta' (var 0))
  (pi (diag (var 3) (var 2)) (pi (diag' (var 4) (var 3) (var 0)) B))))
def resultC (B : Term) := allP (pi (J (var 1) (var 0)) (pi (J' (var 2) (var 1) (var 0)) B))
def resultW := resultC (a2 (var 3) omega omega')
def resultB := resultC (app (a2 (var 2) omega omega')
  (a4 (var 1) omega omega' (plus (var 1)) (plus (var 0))))
def shiftTy (T : Term) := match T with
  | pi _ (pi _ B) => allP ((B.sub (lift (single (plus (var 1))))).inst (plus (var 0)))
  | _ => s

set_option maxRecDepth 10000
set_option maxHeartbeats 450000

private theorem acceptH : check table 40 [handler] (H 1 0) = some (resultH s) := by rfl
private theorem acceptH' : check table 41 [handler] (H 0 0) =
    some (resultH (pow (node (inner (var 1)) (inner (var 0))))) := by rfl
private theorem acceptC : check table 38 [handler] (C 1 0) = some resultW := by rfl
private theorem acceptS : check table 42 [handler] (step (C 1 0)) = some (shiftTy resultW) := by rfl
private theorem acceptS' : check table 43 [handler] (step (C 0 0)) = some (shiftTy resultB) := by rfl

theorem accepts : check table 44 [handler] (stage 1 0) = some s := by
  unfold stage run a6 a4 a2
  rw [check, check, check, check, check, check, acceptC, acceptH, acceptH', acceptS, acceptS']
  rfl

theorem seed {φ : Env} (g : Means table φ) : R P [read φ handler] (read φ (stage 1 0)) Loop.s := by
  have d : R P [] (read φ handler) (read φ s) :=
    sound (Γ := []) (k := 14) g ⟨fun t => .ax t, fun t => by cases t⟩ rfl
  rw [s, read, g.star] at d
  have h := sound (Γ := [handler]) g (valid (Has.start d)) accepts
  rw [s, read, g.star] at h
  exact h

end FrontierResearch.ExtraArgument.Literal
