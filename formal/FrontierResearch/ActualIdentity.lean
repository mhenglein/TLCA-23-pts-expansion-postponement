import FrontierResearch.SingleChangeFinal

namespace FrontierResearch.ActualIdentity
open Tm Regular
open NormalTelescope (Rules Tel Supply prod feed abs closed closeProd closeAbs anywhere)
open NormalReturn (arr)
universe u
variable {S : Type u} {P : Spec S} {Γ Z Δ : List (Tm S)} {e : S} {m Y E : Tm S}
  {σ : Nat → Tm S}

/-- The same normal telescope is used twice. Once it binds the
    variables of E, once it supplies the arguments of the abstraction. -/
def copy (Z : List (Tm S)) (E : Tm S) := feed Z var (abs Z E)
def delay (Z : List (Tm S)) (E : Tm S) := prod Z (copy Z E)
def ident (Y : Tm S) := lam Y (var 0)
def old (Z : List (Tm S)) (E : Tm S) := arr (prod Z E) (delay Z E)

theorem identity (r : Rules P e) (y : R P [] Y (sort e)) :
    R P [] (ident Y) (arr Y Y) :=
  .abs (.start y) (SingleChange.arrow r y y)

theorem copySorted (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) :
    R P Z (copy Z E) (sort e) := by
  have d : Supply P Z Z var := by simpa using SingleChange.variables z.valid Tel.nil.valid
  have a := z.valid.sorts r.ax
  exact d.use (closeProd r z a) (anywhere (closeAbs r z x a) z.valid)

theorem applied (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (σ : Nat → Tm S) :
    (copy Z E).sub σ = feed Z σ (abs Z E) := by
  unfold copy
  rw [NormalTelescope.feedSub, closed (closeAbs r z x (z.valid.sorts r.ax))]
  rfl

theorem instanceSorted (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (d : Supply P Z Γ σ) : R P Γ ((copy Z E).sub σ) (sort e) := by
  rw [applied r z x]
  have a := z.valid.sorts r.ax
  exact d.use (closeProd r z a) (anywhere (closeAbs r z x a) d.valid)

theorem copyRed (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (σ : Nat → Tm S) :
    Red ((copy Z E).sub σ) (E.sub σ) := by
  rw [applied r z x]
  have t := NormalTelescope.beta Z σ E
  rw [closed (closeAbs r z x (z.valid.sorts r.ax))] at t
  exact t

theorem delayRed (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) :
    Red (delay Z E) (prod Z E) := by
  have t := copyRed r z x var
  rw [sub_id, sub_id] at t
  exact SingleChange.packRed Z t

theorem oldRed (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) :
    Red (old Z E) (arr (prod Z E) (prod Z E)) :=
  .pi .refl ((delayRed r z x).ren _)

theorem supplyLonger (d : Supply P Z Γ σ) (w : Valid P .only Δ) :
    Supply P Z (Γ ++ Δ) σ :=
  ⟨SingleChange.concat d.valid w, d.nf, fun h => by
    obtain ⟨_, a, c⟩ := d.get h
    exact ⟨_, SingleChange.longer (SingleChange.concat d.valid w) a, c⟩⟩

def uvar (Γ : List (Tm S)) := var (S := S) Γ.length
def hvar (Γ : List (Tm S)) := var (S := S) (Γ.length + 1)
def useAt (Z Γ : List (Tm S)) (σ : Nat → Tm S) (m : Tm S) :=
  feed Z σ (app m (uvar Γ))

theorem uLookup (y : R P [] Y (sort e)) (Γ Δ : List (Tm S)) :
    Lookup (Γ ++ Y :: Δ) Γ.length Y :=
  SingleChange.beforeVars y (SingleChange.firstVar y Δ) Γ

theorem useOld (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (d : Supply P Z Γ σ) :
    R P (Γ ++ [prod Z E, old Z E]) (useAt Z Γ σ (hvar Γ)) ((copy Z E).sub σ) := by
  have y := closeProd r z x
  have k := closeProd r z (copySorted r z x)
  have a := SingleChange.arrow r y k
  have w := supplyLonger d (SingleChange.pairValid r y k)
  have j := Has.app (w.valid.vars (SingleChange.entry a Γ _)) (w.valid.vars (uLookup y Γ _))
  rw [inst_ren_succ] at j
  exact w.use k j

end FrontierResearch.ActualIdentity
