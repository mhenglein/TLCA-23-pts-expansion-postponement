import FrontierResearch.LastCallNormal
import FrontierResearch.TwoActualIterate

namespace FrontierResearch.LastCall
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules Tel Supply)
open Delay (advance)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p q t : S}
  {A B U V W E f g b c a d m n z w : Tm S} {σ : Nat → Tm S} {j lo : Nat} {k l : Nat → Bool}

open HeadCall (CanType)
open SortArgument (five)
open NormalTelescope (Blocks seven)
open SupplyReturn (cofinalCall)

theorem withLocals (d : Blocks P Z Γ σ) (h : Before Γ.length Z σ) : Before 0 Z σ := by
  intro j U g _
  rcases Nat.lt_or_ge j Γ.length with l | l
  · rw [d.fixed l]
    exact .nonLam (by intro _ _ eq; cases eq) _
  · exact h g l

/-- Work in the whole source context, including g. Its declaration
    is normal there. The target declaration need not be normal. -/
theorem fixedFive (r : Rules P e) {W : Tm S} (z : Tel P Z)
    (d : Blocks P Z (W :: Γ) σ) (h : Before (W :: Γ).length Z σ)
    (x : CanType P Z (five e)) : CanType P (W :: Γ) (five e) := by
  obtain ⟨_, _, _, p, y, _⟩ := ContextForce.sortedBody
    (m := SortArgument.call e) r.ax ⟨_, .refl, x⟩
  obtain ⟨_, rfl, u⟩ := ContextForce.spine p
  cases u.fromSort
  obtain ⟨A, B, f, a, _⟩ := Pair.appInv y
  cases Uniqueness.view (Subject.sound f) with
  | varAt l _ =>
    have t := z.normalLookup l
    cases t.frozen (Pair.varInv f l)
    obtain ⟨_, j⟩ := FailedReturn.assigned z.valid l
    have c := instanceCofinal r z j t d.supply (withLocals d h)
    obtain ⟨_, g, v⟩ := d.supply.get l
    rw [d.fixed (Nat.zero_lt_succ _)] at g
    cases Uniqueness.view (Subject.sound a) with
    | ax ax eq =>
      have k := d.supply.valid.sorts ax
      obtain ⟨_, _, m, w⟩ := cofinalCall c g v k (convSub eq σ)
      exact ⟨_, .abs (.wk m (d.supply.valid.sorts r.ax)) (NormalTelescope.dummySort r w)⟩

theorem fixedSeven (r : Rules P e) {W : Tm S} (z : Tel P Z)
    (d : Blocks P Z (V :: W :: Γ) σ) (h : Before (V :: W :: Γ).length Z σ)
    (x : R P Z (seven e) (sort e)) : R P (V :: W :: Γ) (seven e) (sort e) := by
  have q := instanceCofinal r z x (NormalTelescope.sevenNF e) d.supply (withLocals d h)
  have y : D P _ ((seven e).sub σ) (sort e) :=
    transport (Subject.sound x) (d.supply.ordinary z)
  rw [NormalTelescope.sevenFixed d] at q y
  obtain ⟨_, _, a, b⟩ := q .refl
  cases (NormalTelescope.sevenNF e).frozen a
  exact (NormalTelescope.sevenNF e).retype b y

theorem noLater (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (n : NF E)
    (d : Supply P Z [] σ) (h : Before 0 Z σ) (lo j : Nat) :
    ¬ ClosedReturn.Lost P [] (advance j (TwoActual.sample e lo Z E σ)) := by
  have v : TwoActual.Input P e Z E σ := ⟨r, z, x, n, d⟩
  have c := v.push (instanceCofinal r z x n d h) lo
  exact fun u => TwoActual.noSort.mp u (c (Budget.later (Nat.zero_le j) _))

theorem noSix (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (n : NF E)
    (d : Supply P Z [] σ) (h : Before 1 Z σ) (lo : Nat) :
    R P [] (advance 6 (TwoActual.sample e lo Z E σ)) (sort e) :=
  let v : TwoActual.Input P e Z E σ := ⟨r, z, x, n, d⟩
  (v.atSix lo).mpr (lastFree r z x n d h)

end FrontierResearch.LastCall
