import FrozenChain

namespace FrontierResearch.Frozen
open Tm Regular
open NormalTelescope (applyConv)
open Uniqueness (piParts)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {G Γ Δ Z : List (Tm S)} {s t : S} {A B X Y T U V W F : Tm S}
  {u v a b c f g h n r x y z m : Tm S} {σ τ : Nat → Tm S} {i j l : Nat}
open Uniqueness (view)
open ResidualCall (Source Site call reflMap)
variable {H : Source S} {d M N : Tm S} {ρ : Nat → Nat} {p q o : S}

open ReturnSite (input lhs rhs argument first second actual place)
open FreshApplied (Fresh)
variable {e : S} {L : Tm S}

/-- The same two variables are now binders above G.
    The failure data sit in an extension of G, never in a replacement for G. -/
def Witness (P : Spec S) (e : S) (G : List (Tm S)) :=
  ∃ Γ L U z, R P (Γ ++ G) L (sort e) ∧ Red L U ∧ R P (Γ ++ G) z U ∧
    ∀ ⦃v T s⦄, Red z v → R P (Γ ++ G) v T → R P (Γ ++ G) T (sort s) → False

def put (a : Tm S) (σ : Nat → Tm S) : Nat → Tm S
  | 0 => a
  | i+1 => σ i

theorem Shift.put (h : Shift P G Γ Δ σ) (a₁ : D P (Δ ++ G) a (A.sub σ)) :
    Shift P G (A :: Γ) Δ (Frozen.put a σ) := by
  refine ⟨⟨h.ordinary.valid, ?_⟩, ?_⟩
  · intro i T l
    cases l with
    | zero => rw [sub_ren]; exact a₁
    | succ u => rw [sub_ren]; exact h.ordinary.vars u
  · intro i
    exact h.fixed i

theorem outside (v : Valid P .only (Γ ++ G)) :
    Shift P G [] Γ (fun i => var (i + Γ.length)) := by
  refine ⟨⟨⟨fun h => Subject.sound (v.sorts h), fun h => Subject.sound (v.vars h)⟩, ?_⟩,
    fun _ => rfl⟩
  intro i T h
  suffices R P (Γ ++ G) (var (i + Γ.length)) (old Γ T) by
    rw [← ren_as_sub]
    exact Subject.sound this
  induction Γ with
    | nil =>
      change R P G (var i) (T.ren id)
      rw [Spines.renId]
      exact v.vars h
    | cons A Γ j =>
      obtain ⟨_, p⟩ := ProductHead.previous (v.vars .zero)
      have a := Has.wk (j (valid p)) p
      unfold old at *
      rw [ren_ren] at a
      exact a

theorem reentry (h : Witness P e G) (r : NormalTelescope.Rules P e) :
    Block P G (input e) (lhs e) (rhs e) := by
  obtain ⟨Γ, L, U, z, l, d, x, no⟩ := h
  have a := Subject.sound l
  have b := Has.conv rfl (Subject.sound x) a (.symm (.red d))
  have j := ((outside (Γ := Γ) (G := G) (valid x)).put (A := sort e) a).put (A := var 0) b
  apply Block.move j
  unfold lhs rhs
  rw [ReturnSite.guardSub, ReturnSite.guardSub]
  apply Block.test (ReturnSite.guardSort r l (ReturnSite.idAt r l d x))
  intro W t f
  exact (ReturnSite.guardLoss (L := L) r x no ⟨_, t, _, f⟩).elim

theorem noLocalAnswer (h : Witness P e G) (r : NormalTelescope.Rules P e) :
    ¬ Answer P G (input e) (argument e) (lhs e) := by
  rintro ⟨_, g, x⟩
  obtain ⟨_, _, l, y, _⟩ := Repair.generation x
  obtain ⟨Γ, L, U, z, v, d, p, n⟩ := h
  have a := Subject.sound v
  have b := Has.conv rfl (Subject.sound p) a (.symm (.red d))
  have j := ((outside (Γ := Γ) (G := G) (valid p)).put (A := sort e) a).put (A := var 0) b
  have moved := g.move j
  unfold lhs at moved
  rw [ReturnSite.guardSub] at moved
  obtain ⟨_, k, s, _⟩ := moved.test (ReturnSite.guardSort r v (ReturnSite.idAt r v d p))
  obtain ⟨X, _, rfl, t, _⟩ := ((l.sub _).trans k).pi_inv
  obtain ⟨_, a₁⟩ := domain s
  apply ReturnSite.guardLoss (L := L) r p n
  have y₁ := Has.prod a₁ (((valid a₁).extend a₁).sorts r.ax) (r.rule _)
  have u : Red (ReturnSite.guardAt e L z) (pi X (sort e)) := by
    have t' := Red.pi t (show Red (sort e) (sort e) from .refl)
    change Red ((rhs e).sub (put z (put L (fun i => var (i + Γ.length))))) _ at t'
    unfold rhs at t'
    rw [ReturnSite.guardSub] at t'
    exact t'
  exact ⟨_, u, _, y₁⟩

end FrontierResearch.Frozen
