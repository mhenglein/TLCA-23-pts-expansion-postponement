import FrontierResearch.ActualIdentityPlug

namespace FrontierResearch.ActualIdentity
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules Tel Supply prod closeProd anywhere wrap)
open NormalReturn (arr)
open SingleChange (tag SomeSort)
open HeadCall (CanType Recover)
universe u
variable {S : Type u} {P : Spec S} {Γ Z Δ : List (Tm S)} {e : S} {T m I f E : Tm S}
  {σ : Nat → Tm S}

theorem exposeTag (v : Valid P .only Γ) (t : SomeSort P Γ (tag e I m)) :
    Recover P Γ (wrap e m) := by
  obtain ⟨_, _, k, y⟩ := t
  obtain ⟨_, _, rfl, _, b⟩ := k.pi_inv
  obtain ⟨_, rfl, l⟩ := ContextForce.spine b
  obtain ⟨_, z⟩ := codomain y
  obtain ⟨_, _, _, u, _⟩ := Pair.appInv z
  exact ContextForce.drop v ⟨_, l, _, u⟩

theorem reopen (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (d : Supply P Z Γ σ) (w : Valid P .only Δ) (t : SomeSort P Δ (body e Z Γ σ E f)) :
    Recover P (Γ ++ prod Z E :: Δ) (wrap e (useAt Z Γ σ f)) := by
  have y := closeProd r z x
  have a := SingleChange.unpack (Γ := [prod Z E]) (Tel.nil.valid.extend y) w
    (T := prod Γ (inside e Z Γ σ E f)) t
  have v := w.extend (anywhere y w)
  exact exposeTag (SingleChange.concat d.valid v) (SingleChange.unpack d.valid v a)

theorem original (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (d : Supply P Z Γ σ) :
    R P [old Z E] (body e Z Γ σ E (hvar Γ)) (sort e) := by
  have y := closeProd r z x
  have a := SingleChange.arrow r y (closeProd r z (copySorted r z x))
  have v := useOld r z x d
  have b := SingleChange.oldTag r (SingleChange.longer (valid v)
    (instanceSorted r z x d)) v
  exact .prod (anywhere y (Tel.nil.valid.extend a)) (SingleChange.pack r d.valid b)
    (r.rule _)

theorem before (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (d : Supply P Z Γ σ) :
    R P [] (pi (old Z E) (body e Z Γ σ E (hvar Γ))) (sort e) :=
  .prod (SingleChange.arrow r (closeProd r z x) (closeProd r z (copySorted r z x)))
    (original r z x d) (r.rule _)

theorem normalWrapper (d : Supply P Z Γ σ) : NF (wrap e (useAt Z Γ σ (hvar Γ))) := by
  have v := d.normal (f := app (hvar Γ) (uvar Γ)) (.app .var .var
    (by intro _ _ h; cases h)) (by intro _ _ h; cases h)
  exact .lam .sort (v.1.ren _)

theorem beforeWrapper (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (d : Supply P Z Γ σ) :
    CanType P (Γ ++ [prod Z E, old Z E]) (wrap e (useAt Z Γ σ (hvar Γ))) := by
  have v := useOld r z x d
  exact ⟨_, .abs (.wk v ((valid v).sorts r.ax))
    (NormalTelescope.dummySort r (SingleChange.longer (valid v) (instanceSorted r z x d)))⟩

theorem recoverSupply (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (n : NF E)
    (d : Supply P Z Γ σ) (w : Recover P (Γ ++ [prod Z E])
      (wrap e (useAt Z Γ σ (ident (prod Z E))))) : SomeSort P Γ (E.sub σ) := by
  obtain ⟨_, _, _, k, u, b⟩ := ContextForce.sortedBody r.ax w
  exact transfer r z x d (afterSupply r z x n d k u) b

theorem recoverVariable (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (d : Supply P Z Γ σ) (w : Recover P (Γ ++ [prod Z E, arr (prod Z E) (prod Z E)])
      (wrap e (useAt Z Γ σ (hvar Γ)))) : SomeSort P Γ (E.sub σ) := by
  obtain ⟨_, _, _, k, u, b⟩ := ContextForce.sortedBody r.ax w
  exact transfer r z x d (asVariable r z x d k u) b

end FrontierResearch.ActualIdentity
