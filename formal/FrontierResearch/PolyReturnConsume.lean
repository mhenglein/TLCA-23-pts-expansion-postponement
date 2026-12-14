import FrontierResearch.PolyReturnTrace

namespace FrontierResearch.PolyReturn
open Tm Regular
open NormalReturn (arr)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e : S} {A B X Y G f g b a z : Tm S}
  {σ : Nat → Tm S} {i l : Nat} {path : List Bool}

theorem Witness.next (v : Witness P e Γ (pi A B) b (true::path)) (a : Tm S) :
    Witness P e Γ (B.inst a) b path := by
  obtain ⟨x, G, g, h⟩ := v
  obtain ⟨_, l, eq⟩ := g.next h.symm a
  exact ⟨x, _, l, eq⟩

theorem Witness.last (v : Witness P e Γ (pi A B) b []) : pi A B = b := by
  obtain ⟨_, _, g, h⟩ := v
  exact g.last h.symm

theorem Watches.arrow (v : Watches P e Γ (pi A B) (arr X Y) σ) (a : Tm S) :
    Watches P e Γ (B.inst a) Y σ :=
  fun g => (v (address.right g _)).next a

def push (σ : Nat → Tm S) (a : Tm S) (i : Nat) := (lift σ i).inst a

theorem pushZero (σ : Nat → Tm S) (a : Tm S) : push σ a 0 = a := rfl

theorem pushSucc (σ : Nat → Tm S) (a : Tm S) (i : Nat) :
    push σ a (i+1) = σ i := inst_ren_succ _ _

theorem pushSub (σ : Nat → Tm S) (a B : Tm S) :
    (B.sub (lift σ)).inst a = B.sub (push σ a) := sub_sub B _ _

theorem Watches.all (v : Watches P e Γ (pi A B) (pi (sort e) Y) σ)
    (z : Conv B (Y.sub (lift σ))) (y : D P Γ a (sort e)) :
    Watches P e Γ (B.inst a) Y (push σ a) := by
  intro i path g
  cases i with
  | zero =>
    have f : Follows path (Y.sub (lift σ)) := ⟨_, .refl, (address.tip g).sub rfl⟩
    exact ⟨y, B, f.conv z.symm, rfl⟩
  | succ i =>
    rw [pushSucc]
    exact (v (address.all g _)).next a

end FrontierResearch.PolyReturn
