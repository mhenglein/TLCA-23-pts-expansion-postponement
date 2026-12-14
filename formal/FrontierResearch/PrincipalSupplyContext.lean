import FrontierResearch.PrincipalSupplyCriterion

namespace FrontierResearch.PrincipalSupply
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Rules Tel ClosedSpecializes)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e q s t : S}
  {A X T U V g b c a d m n z : Tm S} {i j k l : Nat}

def WN (T : Tm S) := ∃ U, Red T U ∧ NF U

def Weak (Γ : List (Tm S)) := ∀ {i A}, Lookup Γ i A → WN A

theorem lower (h : WN (sh A)) : WN A := by
  obtain ⟨_, l, n⟩ := h
  have k := l.ren Nat.pred
  rw [sh, Thin.lower] at k
  exact ⟨_, k, n.ren _⟩

theorem moveId {mode : Mode} (z : MapTo P mode Γ Δ var) (x : Has P mode Γ m T) :
    Has P mode Δ m T := by
  have y := transport x z
  rwa [sub_id, sub_id] at y

structure Between (P : Spec S) (Γ Δ : List (Tm S)) : Prop where
  tel : Tel P Δ
  forward : MapTo P .ordinary Γ Δ var
  back : MapTo P .only Δ Γ var

theorem normalize (r : Rules P e) (test : ClosedSpecializes P e)
    (h : Valid P .only Γ) (n : Weak Γ) : ∃ Δ, Between P Γ Δ := by
  induction Γ with
  | nil =>
    exact ⟨[], .nil, ⟨⟨fun v => .ax v, fun i => by cases i⟩, fun i => by cases i⟩,
      ⟨h, fun i => by cases i⟩⟩
  | cons A Γ j =>
    obtain ⟨_, d⟩ := ProductHead.previous (h.vars .zero)
    obtain ⟨Δ, b⟩ := j (valid d) (fun g => lower (n (.succ g)))
    obtain ⟨X, l, u⟩ := lower (n .zero)
    have a := moveId b.forward (Subject.sound d)
    have x := (normal r test b.tel u (Subject.reduction a l)).sort
    have k := Subject.sound x
    refine ⟨X :: Δ, .cons b.tel u x, ⟨(valid k).extend k, ?_⟩, ⟨h, ?_⟩⟩
    · intro i U q
      rw [sub_id]
      cases q with
      | zero => exact .conv rfl (.start k) (.wk a k) (.symm (.red (l.ren _)))
      | succ t =>
        have y := b.forward.vars t
        rw [sub_id] at y
        exact .wk y k
    · intro i U q
      rw [sub_id]
      cases q with
      | zero => exact .reduce rfl (.start d) (l.ren _)
      | succ t =>
        have y := b.back.vars t
        rw [sub_id] at y
        exact .wk y d

theorem weak (r : Rules P e) (test : ClosedSpecializes P e)
    (h : Valid P .only Γ) (n : Weak Γ) (v : NF m) (d : D P Γ m T) : Answer P Γ m T := by
  obtain ⟨_, b⟩ := normalize r test h n
  rcases normal r test b.tel v (moveId b.forward d) with ⟨_, _, x, y, c⟩ | ⟨_, x, c⟩
  · exact .inl ⟨_, _, moveId b.back x, moveId b.back y, c⟩
  · exact .inr ⟨_, moveId b.back x, c⟩

theorem persistent (r : Rules P e) (test : ClosedSpecializes P e)
    (h : Valid P .only Γ) (n : Weak Γ) (v : WN m) (d : D P Γ m (sort s)) :
    ∀ ⦃V⦄, Red m V → ∃ U, Red V U ∧ NF U ∧ R P Γ U (sort s) := by
  obtain ⟨U, l, u⟩ := v
  intro V k
  exact ⟨_, u.down ((Conv.red k).symm.trans (.red l)), u,
    (weak r test h n u (Subject.reduction d l)).sort⟩

end FrontierResearch.PrincipalSupply
