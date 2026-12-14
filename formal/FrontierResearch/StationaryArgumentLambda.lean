import FrontierResearch.StationaryArgument

namespace FrontierResearch.StationaryArgument.Lambda
open Tm Regular Probe PrefixCalls VariableArgument BareResult ExtraArgument.Fixed
open PrefixCalls.Control (wide locked unstable)
universe u
variable {S : Type u} {P : Spec S} {e : S} {T : Tm S}

/-- The polymorphic function sending F to its eta expansion. -/
def G (e : S) := pi (sort e) (pi (pi (var 0) (sort e)) (pi (var 1) (sort e)))
def H (e : S) := lam (sort e) (lam (pi (var 0) (sort e)) (lam (var 1) (app (var 1) (var 0))))

-- Four inner binders v, F, z, u. Index 4 in their body is h.
def family (e : S) (h : Tm S) :=
  PrefixCalls.Control.close e (app (app (app h (var 3)) (var 2)) (var 1))
def openT (e : S) := family e (var 4)
def closedT (e : S) := family e (H e)

/-- The domains at f, a and the final redex all mention h. -/
def body (e : S) (t : Tm S) := pi (pi (openT e) (sort e))
  (pi (family e (var 5)) (pi (sort e) t))
def B (e : S) := body e (call (family e (var 7)))
def C (e : S) := body e V
def large (e : S) := pi (G e) (B e)
def small (e : S) := pi (G e) (C e)

theorem normal (e : S) : NF (H e) :=
  .lam .sort (.lam (.pi .var .sort) (.lam .var (.app .var .var (by intro _ _ h; cases h))))

theorem closed (e : S) (σ : Nat → Tm S) : (H e).sub σ = H e := rfl

theorem bare (e : S) (i : Nat) : Bare (family e (var i)) :=
  .prod .sort (.prod (.prod .var .sort) (.prod .var (.prod .sort
    (.app (.app (.app .var .var) .var) .var))))

theorem smallBare (e : S) : Bare (small e) :=
  .prod (.prod .sort (.prod (.prod .var .sort) (.prod .var .sort)))
    (.prod (.prod (bare e 4) .sort) (.prod (bare e 5) (.prod .sort (.app .var .var))))

theorem changed (e : S) : Change (large e) (small e) :=
  .under (.under (.under (.under (.walk (Walk.atRoot (A := family e (var 7))
    .nil (bare e 7).fixed (app (var 3) (var 0)) (var 1))))))

/-- Contract just the first two applications of H. This exposes the
    earlier four-binder obstruction, with its last redex intact. -/
theorem expose (e : S) : Red (closedT e) (wide e) := by
  apply Red.pi .refl
  apply Red.pi .refl
  apply Red.pi .refl
  apply Red.pi .refl
  apply Red.app _ .refl
  exact .trans (.app (.beta (b := lam (pi (var 0) (sort e))
    (lam (var 1) (app (var 1) (var 0))))) .refl)
    (.beta (b := lam (var 4) (app (var 1) (var 0))))

theorem impossible (d : Red ((C e).inst (H e)) T)
    (c : Change ((B e).inst (H e)) T) : False := by
  obtain ⟨_,_,rfl,_,c₁⟩ := c.product
  obtain ⟨_,_,eq,_,d₁⟩ := d.pi_inv
  cases eq
  obtain ⟨_,_,rfl,_,c₂⟩ := c₁.product
  obtain ⟨_,_,eq,_,d₂⟩ := d₁.pi_inv
  cases eq
  obtain ⟨_,_,rfl,_,c₃⟩ := c₂.product
  obtain ⟨_,_,eq,_,d₃⟩ := d₂.pi_inv
  cases eq
  cases neutral d₃
  change Change (call (closedT e)) V at c₃
  have r : Red (call (closedT e)) (call (wide e)) := .app (.lam (expose e) .refl) .refl
  obtain ⟨_,q,l⟩ := c₃.project r
  cases neutral l
  cases q with
  | walk w => cases Rigid.walk (Rigid.call (locked e) (unstable e)) w

end FrontierResearch.StationaryArgument.Lambda
