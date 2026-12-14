import HeadClosure
import FrontierResearch.PredicateBinderFinal

/-! C107 tested at the full call and at the predicate separately.
Only the weak-head path matters for the forward implication. -/
namespace FrontierResearch.HeadDelivery
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open NormalTelescope
open NormalReturn (arr arrRen)
open ContextStep (sh)
open TwinStream (Head)
variable {e p q o : S} {Z : List (Tm S)} {w v w' : Params P}
  {M N F L Q K : Tm S}

open PredicateBinder (base after testTy PairData both baseSort testSort Compare)
open SingleChange (SomeSort)
open NeutralReflect (Generated Covered Tree)
open TwoActual (Six)
variable {I L p₀ : Tm S} {lo : Nat}

def Test (P : Spec S) (e : S) (p₀ : Tm S) := Reaches P [] p₀ (testTy e)
def Call (P : Spec S) (e : S) (p₀ : Tm S) := Reaches P [] (app p₀ (after e)) (sort e)

theorem Test.call (r : Rules P e) (h : Test P e p₀) : Call P e p₀ := by
  obtain ⟨_, q, k⟩ := h
  have n := (PredicateBinder.normal e).2.1
  have u := Closure.nf n (Subject.sound (both r).2) (Subject.sound (baseSort r))
  exact ⟨_, .app q .refl, Closure.app (B := sort e) k u⟩

theorem wnormal (r : Rules P e) (w : PrincipalSupply.WN p₀) (v : PairData P e p₀ I L) :
    Test P e p₀ :=
  Reaches.ofWN w (Subject.sound v.typed) (Subject.sound (testSort r))

theorem firstProduct (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (u : Generated P Γ m) (x : D P Γ m (sort s))
    (j : Head m (dummy e L)) : Generated P Γ L ∧ SomeSort P Γ L := by
  have y := (valid x).sorts r.ax
  have k := u.follow j (a := sort e) .sort y x
  rw [inst_ren_succ] at k
  exact ⟨k, k.sort r test c⟩

theorem atCall (r : Rules P e) (six : Six P e lo) (v : PairData P e p₀ I L)
    (u : Generated P [] (app p₀ (after e))) :
    Generated P [] L ∧ SomeSort P [] L := by
  have d : R P [] (app p₀ (after e)) (sort e) := .app (B := sort e) v.typed (both r).2
  exact firstProduct r ((TwoActual.sixth r lo).mpr six) ⟨_, _, NeutralReflect.empty P⟩
    u (Subject.sound d) v.exposes

theorem succeeds (r : Rules P e) (six : Six P e lo) (v : PairData P e p₀ I L)
    (h : Call P e p₀) : Generated P [] L ∧ SomeSort P [] L :=
  atCall r six v (Reaches.generated r ((TwoActual.sixth r lo).mpr six)
    ⟨_, _, NeutralReflect.empty P⟩ r.ax h)

theorem callTest (r : Rules P e) (lo : Nat) : Six P e lo ↔ Compare P e (Call P e) := by
  constructor
  · intro s p₀ I L v h
    exact (succeeds r s v h).2
  · intro u
    apply (PredicateBinder.weakTests r lo).compare.mpr
    intro p₀ I L v w
    exact u v ((wnormal r w v).call r)

theorem predicateTest (r : Rules P e) (lo : Nat) : Six P e lo ↔ Compare P e (Test P e) := by
  constructor
  · intro s p₀ I L v h
    exact (callTest r lo).mp s v (h.call r)
  · intro u
    apply (PredicateBinder.weakTests r lo).compare.mpr
    intro p₀ I L v w
    exact u v (wnormal r w v)

theorem restriction {G : Prop} (r : Rules P e) (t : PredicateBinder.Tests P e (fun _ => True) G)
    (lo : Nat) : G ↔ Six P e lo ∧ Compare P e (fun p => ¬ Call P e p) := by
  constructor
  · intro g
    have h : Compare P e (fun _ => True) := t.compare.mp g
    exact ⟨(callTest r lo).mpr (fun {_ _ _} d _ => h d trivial),
      fun {_ _ _} d _ => h d trivial⟩
  · rintro ⟨s, h⟩
    apply t.compare.mpr
    intro p₀ I L d _
    by_cases w : Call P e p₀
    · exact (succeeds r s d w).2
    exact h d w

end FrontierResearch.HeadDelivery
