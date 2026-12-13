import FrontierResearch.ExtraArgument.Early.Frames

/-! The exact initial function types, before any joins at application.
    The first factor of C′ is needed separately from S C′. -/
namespace FrontierResearch.ExtraArgument.Early
open Tm Regular Literal
open Delay (P)

def base (φ : Env) := [read φ handler]
def hBody (j : Nat) :=
  if j = 1 then s else pow (node (inner (var 1)) (inner (var 0)))
def cType (j : Nat) := if j = 1 then resultW else resultB
def rest : Code → Code
  | pi _ (pi _ z) => z
  | _ => s

set_option maxRecDepth 10000
set_option maxHeartbeats 450000

private theorem hLeft : check table 40 [handler] (H 1 0) = some (resultH s) := by rfl
private theorem hRight : check table 41 [handler] (H 0 0) = some (resultH (hBody 0)) := by rfl
private theorem cLeft : check table 38 [handler] (C 1 0) = some resultW := by rfl
private theorem cRight : check table 38 [handler] (C 0 0) = some resultB := by rfl

variable {φ : Env} {j : Nat}

theorem validBase (g : Means table φ) : Valid P .only (base φ) := valid (seed g)

theorem hStart (g : Means table φ) (hj : j = 1 ∨ j = 0) :
    R P (base φ) (read φ (H j 0)) ((indices φ).ty (read φ (rest (resultH (hBody j))))) := by
  rcases hj with rfl | rfl
  · exact sound (Γ := [handler]) g (validBase g) hLeft
  · exact sound (Γ := [handler]) g (validBase g) hRight

theorem cStart (g : Means table φ) (hj : j = 1 ∨ j = 0) :
    R P (base φ) (read φ (C j 0)) ((predicates φ).ty (read φ (rest (cType j)))) := by
  rcases hj with rfl | rfl
  · exact sound (Γ := [handler]) g (validBase g) cLeft
  · exact sound (Γ := [handler]) g (validBase g) cRight

theorem hShape (hj : j = 1 ∨ j = 0) : test 45 [] (rest (resultH (hBody j))) = true := by
  rcases hj with rfl | rfl <;> rfl

theorem cShape (hj : j = 1 ∨ j = 0) : test 45 [] (rest (cType j)) = true := by
  rcases hj with rfl | rfl <;> rfl

end FrontierResearch.ExtraArgument.Early
