import FrontierResearch.ActualIdentityRoute

namespace FrontierResearch.ActualIdentity
open Tm Regular
open NormalTelescope (Rules Tel Supply prod closed closeProd anywhere wrap)
open SingleChange (tag SomeSort)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p : S} {T m A I f g E : Tm S}
  {σ : Nat → Tm S} {b a X : Tm S} {n : Nat}

/-- Compare the actual declaration at an intermediate stage to the
    initial declaration. The old return still bounds every assignment. -/
theorem oldOrigin (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (a : R P [] A (sort e)) (j : Red (old Z E) A)
    (b : R P (Γ ++ [prod Z E, A]) (useAt Z Γ σ (hvar Γ)) T) :
    Red ((copy Z E).sub σ) T := by
  have w := closeProd r z (copySorted r z x)
  refine SingleChange.feeds Z σ ?_ b
  intro X u
  rw [closed w]
  obtain ⟨_, _, p, _, l⟩ := Pair.appInv u
  obtain ⟨_, _, eq, _, t⟩ := (j.trans (Pair.varInv p (SingleChange.entry a Γ _))).pi_inv
  cases eq
  have g := t.sub (Tm.single (uvar Γ))
  rw [← inst, inst_ren_succ] at g
  exact g.trans l

theorem accept (r : Rules P e) (x : R P Γ I (sort e))
    (u : R P Γ m T) (v : R P Γ T (sort p)) (j : Red I T) :
    R P Γ (tag e I m) (sort e) := by
  have y := NormalTelescope.checkSorted r x
  have w := Has.abs (Has.wk u ((valid u).sorts r.ax)) (NormalTelescope.dummySort r v)
  have k := Has.start y
  have l : Red (NormalTelescope.check e I) (NormalTelescope.check e T) :=
    .pi (.pi .refl (j.ren _)) .refl
  exact .prod y (.app (.reduce rfl k (l.ren _)) (.wk w y)) (r.rule _)

theorem restore (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (d : Supply P Z Γ σ) (a : R P [] A (sort e)) (j : Red (old Z E) A)
    (t : Recover P (Γ ++ [prod Z E, A]) (wrap e (useAt Z Γ σ (hvar Γ)))) :
    R P [A] (body e Z Γ σ E (hvar Γ)) (sort e) := by
  obtain ⟨_, _, _, k, u, v⟩ := ContextForce.sortedBody r.ax t
  have n := d.normal (f := app (hvar Γ) (uvar Γ)) (.app .var .var
    (by intro _ _ h; cases h)) (by intro _ _ h; cases h)
  cases n.1.frozen k
  have l := oldOrigin r z x a j u
  have b := accept r (SingleChange.longer (valid u) (instanceSorted r z x d)) u v l
  exact .prod (anywhere (closeProd r z x) (Tel.nil.valid.extend a))
    (SingleChange.pack r d.valid b) (r.rule _)

theorem restored (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (d : Supply P Z Γ σ) (a : R P [] A (sort e)) (j : Red (old Z E) A) :
    SomeSort P [A] (body e Z Γ σ E (hvar Γ)) ↔
      Recover P (Γ ++ [prod Z E, A]) (wrap e (useAt Z Γ σ (hvar Γ))) :=
  ⟨reopen r z x d (Tel.nil.valid.extend a), fun t => ⟨_, _, .refl, restore r z x d a j t⟩⟩

end FrontierResearch.ActualIdentity
