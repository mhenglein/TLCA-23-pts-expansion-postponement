import FrontierResearch.TwoActualRead

namespace FrontierResearch.TwoActual
open Tm Regular
open NormalTelescope (Rules Tel prod anywhere)
open SingleChange (tag SomeSort)
open Delay (advance)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p q s : S}
  {B T V I E b c d m w : Tm S} {σ : Nat → Tm S} {i j k lo : Nat}

theorem matchTag (r : Rules P e) (x : R P Γ I (sort p))
    (u : R P Γ m T) (y : R P Γ T (sort q)) (c : Conv T I) :
    R P Γ (tag e I m) (sort e) := by
  have h : R P Γ (NormalTelescope.check e I) (sort e) :=
    .prod (NormalTelescope.dummySort r x)
      (((valid x).extend (NormalTelescope.dummySort r x)).sorts r.ax) (r.rule _)
  have w := Has.abs (Has.wk u ((valid u).sorts r.ax)) (NormalTelescope.dummySort r y)
  have j := Uniqueness.piCod (sort e) (Spines.convRen c Nat.succ)
  exact .prod h (NormalTelescope.applyConv (B := sort e) (.start h)
    (.wk w h) (Spines.convRen j _)) (r.rule _)

theorem Input.write (v : Input P e Z E σ) (k : Red (stage e Z E σ) I)
    (j : Red (call Z E σ) m) (i : R P [] I (sort p)) (s : SomeSort P [] (E.sub σ)) :
    R P [] (box e lo (prod Z E) I m) (sort e) := by
  obtain ⟨V, _, r, x⟩ := s
  have y := valid (v.use j)
  have c : Conv V I := (Conv.red (v.ends.trans r)).symm.trans (.red k)
  have b := matchTag v.rules (anywhere i y) (.reduce rfl (v.use j) r) (anywhere x y) c
  have h := Has.prod v.y b (v.rules.rule _)
  exact .prod h (anywhere (finish v.rules lo).1 (Tel.nil.valid.extend h)) (v.rules.rule _)

theorem Input.exact (v : Input P e Z E σ) (k : Red (stage e Z E σ) I)
    (j : Red (call Z E σ) m) :
    R P [] (box e lo (prod Z E) I m) (sort e) ↔
      (∃ p, R P [] I (sort p)) ∧ SomeSort P [] (E.sub σ) :=
  ⟨fun d => ⟨v.readType k d, v.readReturn j ⟨_, _, .refl, d⟩⟩,
    fun ⟨⟨_, i⟩, s⟩ => v.write k j i s⟩

theorem Input.further (v : Input P e Z E σ) (k : Red (stage e Z E σ) I)
    (j : Red (call Z E σ) m) :
    SomeSort P [] (box e lo (prod Z E) I m) ↔
      SomeSort P [] I ∧ SomeSort P [] (E.sub σ) := by
  refine ⟨fun d => ⟨v.readLater k d, v.readReturn j d⟩, ?_⟩
  rintro ⟨⟨_, _, d, i⟩, s⟩
  exact ⟨_, _, boxRed d .refl, v.write (k.trans d) j i s⟩

theorem Input.atSix (v : Input P e Z E σ) (lo : Nat) :
    R P [] (advance 6 (sample e lo Z E σ)) (sort e) ↔ SomeSort P [] (E.sub σ) := by
  rw [v.six, v.exact .refl .refl]
  exact and_iff_right ⟨_, v.initial⟩

theorem Input.belowSix (v : Input P e Z E σ) (lo : Nat) :
    SomeSort P [] (advance 6 (sample e lo Z E σ)) ↔ SomeSort P [] (E.sub σ) := by
  rw [v.six, v.further .refl .refl]
  exact and_iff_right ⟨_, _, .refl, v.initial⟩

end FrontierResearch.TwoActual
