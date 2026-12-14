import FrontierResearch.VariableArgumentControl

namespace FrontierResearch.VariableArgument.Control
open Tm Regular Probe PrefixCalls
open PrefixCalls.Control (wide slim locked unstable formation)
universe u
variable {S : Type u} {P : Spec S} {e : S} {T : Tm S}

def smallTail (e : S) := pi (pi (var 0) (sort e)) (pi (var 1) (pi (sort e) V))

/-- Strip the unchanged outer shape on both sides. The domains on the
    right may have reduced. At the leaf, V has no proper reduct. -/
theorem noTarget (d : Red ((smallTail e).inst (wide e)) T)
    (c : Change ((tail e).inst (wide e)) T) : False := by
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
  change Change (call (wide e)) V at c₃
  cases c₃ with
  | walk w => cases Rigid.walk (Rigid.call (locked e) (unstable e)) w

/-- Even a closed sorted argument can destroy the intermediate demand.
    The function has the tracked assignment, the argument has the exact
    assignment and the application still has a reduction-only typing. -/
theorem typedBoundary (r : ContextInput.Rules P e) :
    Gets P [slim e] .tracked (var 0) (wide e) ∧
    R P [slim e] (wide e) (sort e) ∧
    R P [slim e] (app (var 0) (wide e)) ((smallTail e).inst (wide e)) ∧
    ¬ Gets P [slim e] .tracked (app (var 0) (wide e)) ((tail e).inst (wide e)) := by
  obtain ⟨p,q⟩ := formation r
  have a : R P [slim e] (wide e) (sort e) := .wk p q
  have z : R P [slim e] (var 0) (slim e) := .start q
  refine ⟨⟨_,(strict e).1,z⟩,a,.app (B := smallTail e) z a,?_⟩
  rintro ⟨_,c,h⟩
  obtain ⟨_,_,f,_,l⟩ := Pair.appInv h
  have b : BareResult.Bare (slim e) :=
    .prod .sort (.prod (.prod .var .sort) (.prod .var (.prod .sort (.app .var .var))))
  cases b.fixed (Pair.varInv f .zero)
  exact noTarget l c

end FrontierResearch.VariableArgument.Control
