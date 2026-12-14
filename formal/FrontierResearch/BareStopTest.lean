import FrontierResearch.BareStop

namespace FrontierResearch.BareStop
open Tm Regular ContextStep BareResult DeferredSort
open Universal (Ω)
open NormalIdentity (seven)
universe u v
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e : S}
  {A U V W T X B b a : Tm S}

/-- One ordinary argument suffices. It need not have an R typing.
    The newest declaration supplies an R inhabitant of the stop. -/
theorem recover (r : ContextInput.Rules P e) (test : Test P e)
    (w : R P Γ T (sort e)) (d : Red T U) : HeadCall.Recover P Γ U := by
  have s := (valid w).sorts r.ax
  have h : R P Γ (H e) (sort e) := .prod s (.wk s s) (r.rule _)
  have l : R P (H e :: Γ) (app (var 0) (sh T)) (sort e) :=
    .app (B := sort e) (.start h) (.wk w h)
  let L := app (var 0) (sh T)
  let Δ := L :: H e :: Γ
  let σ := fun n : Nat => (var (n+1) : Tm S)
  have m : MapTo P .ordinary (H e :: Γ) Δ σ := by
    have a := Subject.sound l
    refine ⟨(valid a).extend a,?_⟩
    intro i X j
    rw [show X.sub σ = sh X from (ren_as_sub X Nat.succ).symm]
    exact .wk ((valid a).vars j) a
  have o : Over 0 1 (H e :: Γ) Δ σ := ⟨rfl,fun _ => rfl⟩
  have u : D P Δ (sh (sh U)) (sort e) :=
    Subject.reduction (Subject.sound (.wk (.wk w h) l)) ((d.ren Nat.succ).ren Nat.succ)
  have z : ListAt P Δ ((family e 0).sub σ) (app (var 1) (sh (sh U))) :=
    .arg (A := sort e) (E := app (var 2) (var 0)) (.red .refl) u (.nil (.red .refl))
  have y := Red.app (Red.refl (t := var 1)) ((d.ren Nat.succ).ren Nat.succ)
  obtain ⟨_,a,b⟩ := test (valid w) m o z (by decide) rfl l (r.rule e)
    (.wk l l) y (.reduce rfl (.start l) y)
  obtain ⟨_,rfl,x⟩ := ContextForce.spine a
  obtain ⟨_,_,_,g,_⟩ := Pair.appInv b
  exact ContextForce.drop (valid w) (W := H e)
    (ContextForce.drop (valid l) (W := L) (m := sh U) ⟨_,x,_,g⟩)

theorem contract (r : ContextInput.Rules P e) (t : Test P e) :
    NormalIdentity.Test P e := by
  intro Γ I w
  obtain ⟨_,d,a⟩ := recover r t w (NormalIdentity.step e I).red
  cases NormalIdentity.fixed d
  exact a

theorem universal : (∀ (I : Type v) (H : Spec I), EP H) ↔ Test Ω none :=
  ⟨fun h => ofEP (HeadCall.fixed.mpr (HeadCall.universal.mp h)),
    fun t => NormalIdentity.universal.mpr (contract ContextForce.rules t)⟩

theorem single : EP Delay.P ↔ Test Delay.P () :=
  ⟨ofEP,fun t => NormalIdentity.single.mpr (contract ⟨trivial,fun _ => trivial⟩ t)⟩

end FrontierResearch.BareStop
