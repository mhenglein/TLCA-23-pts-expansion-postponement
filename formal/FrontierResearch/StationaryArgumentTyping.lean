import FrontierResearch.StationaryArgumentLambda

namespace FrontierResearch.StationaryArgument.Lambda
open Tm Regular Probe PrefixCalls VariableArgument ExtraArgument.Fixed
universe u
variable {S : Type u} {P : Spec S} {e : S}

private theorem product {Γ : List (Tm S)} {A b : Tm S} (r : ContextInput.Rules P e)
    (d : R P (A :: Γ) b (sort e)) : R P Γ (pi A b) (sort e) := by
  obtain ⟨_,g⟩ := ProductHead.previous d
  exact .prod g d (r.rule _)

theorem parameter (r : ContextInput.Rules P e) :
    R P [] (G e) (sort e) ∧ R P [] (H e) (G e) := by
  have d : R P [] (sort e) (sort e) := .ax r.ax
  have v := Has.start d
  have f := Has.prod v ((valid v).extend v |>.sorts r.ax) (r.rule _)
  have z := Has.wk v f
  have m : R P [var 1,pi (var 0) (sort e),sort e] (app (var 1) (var 0)) (sort e) :=
    .app (B := sort e) (.wk (.start f) z) (.start z)
  have x := product r ((valid m).sorts r.ax)
  have y := product r x
  exact ⟨product r y,.abs (.abs (.abs m x) y) (product r y)⟩

theorem familySort (r : ContextInput.Rules P e) : R P [G e] (openT e) (sort e) := by
  have g := (parameter r).1
  have d := (valid g).extend g |>.sorts r.ax
  have v := Has.start d
  have f := Has.prod v ((valid v).extend v |>.sorts r.ax) (r.rule _)
  have z := Has.wk v f
  have h : R P [sort e,G e] (var 1) (G e) := .wk (.start g) d
  have p := Has.app h v
  have j := Has.app (.wk p f) (.start f)
  have t := Has.app (.wk j z) (.start z)
  exact product r (product r (product r (product r (.wk t ((valid t).sorts r.ax)))))

theorem formation (r : ContextInput.Rules P e) :
    R P [] (large e) (sort e) ∧ R P [] (small e) (sort e) := by
  have t := familySort r
  have k := Has.prod t ((valid t).extend t |>.sorts r.ax) (r.rule _)
  have a := Has.wk t k
  have d := (valid a).extend a |>.sorts r.ax
  have u := Has.wk (.wk a a) d
  have f := Has.wk (.wk (.start k) a) d
  have z := Has.wk (.start a) d
  have j := (valid z).sorts r.ax
  have l := Has.prod u (.wk j u) (r.rule _)
  have b := Has.app (.wk f u) (.start u)
  have w := Has.app (.abs b l) z
  have p : R P [] (large e) (sort e) := product r (product r (product r (product r w)))
  exact ⟨p,(changed e).sorting p⟩

/-- All data are typable. Even though H is closed and beta-normal,
    no possible assignment of q H gives the tracked conclusion. -/
theorem boundary (r : ContextInput.Rules P e) :
    NF (H e) ∧ R P [] (H e) (G e) ∧
    R P [] (large e) (sort e) ∧ R P [] (small e) (sort e) ∧
    Gets P [small e] .tracked (var 0) (large e) ∧
    R P [small e] (H e) (G e) ∧
    R P [small e] (app (var 0) (H e)) ((C e).inst (H e)) ∧
    ¬ Gets P [small e] .tracked (app (var 0) (H e)) ((B e).inst (H e)) := by
  obtain ⟨p,q⟩ := formation r
  have h := (parameter r).2
  have a : R P [small e] (H e) (G e) := .wk h q
  have z : R P [small e] (var 0) (small e) := .start q
  refine ⟨normal e,h,p,q,⟨_,changed e,z⟩,a,.app (B := C e) z a,?_⟩
  rintro ⟨_,c,g⟩
  obtain ⟨_,_,f,_,l⟩ := Pair.appInv g
  cases (smallBare e).fixed (Pair.varInv f .zero)
  exact impossible l c

end FrontierResearch.StationaryArgument.Lambda
