import IHeadLower

namespace FrontierResearch.IdentityHead
open Tm Regular Root Uniqueness
open Spines (Spine feed renId changeH)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open ClosedWorld (K World Lower Upper)
open TwinStream (Head)
open WeakHead (Step)
universe u
variable {S : Type u} {P : Spec S} {e s : S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {σ : Nat → Tm S} {j : Nat}
  {X Y A B T U f d k i m n b a : Tm S} {xs : List (Tm S)}

open Spines (Future)
open ClosedWorld (validAppend appendTyping)
open ContextStep (sh)

theorem preserveLeft (v : Valid P .only Γ) (u : Valid P .only Δ) :
    Future P Γ (Γ ++ Δ) id := by
  have y := validAppend v u
  refine ⟨y, ?_, ?_⟩
  · intro m T d
    rw [renId, renId]
    exact appendTyping d ⟨fun h => Subject.sound (y.sorts h), fun h => Subject.sound (y.vars h)⟩
  · intro m T d
    rw [renId, renId]
    exact appendTyping d y

theorem preserveRight (v : Valid P .only Γ) (u : Valid P .only Δ) :
    Future P Δ (Γ ++ Δ) (fun i => i + Γ.length) := by
  induction Γ with
  | nil =>
    refine ⟨u, ?_, ?_⟩ <;> intro m T h <;> change Has _ _ _ (m.ren id) (T.ren id) <;>
      rwa [renId, renId]
  | cons X Γ ih =>
    obtain ⟨_, h⟩ := ProductHead.previous (v.vars .zero)
    have y := ih (valid h)
    have z := UpperCall.weaken (appendTyping h y.valid)
    refine ⟨z.valid, fun d => by simpa only [ren_ren, List.length_cons, List.cons_append, Nat.add_succ] using z.ordinary (y.ordinary d),
      fun d => by simpa only [ren_ren, List.length_cons, List.cons_append, Nat.add_succ] using z.only (y.only d)⟩

theorem dropOne (v : Valid P .only Γ) (h : Handles P (X :: Γ) (sh m) (sort e)) :
    Handles P Γ m (sort e) := by
  intro V p
  obtain ⟨_, _, q, t, d⟩ := h (p.ren Nat.succ)
  cases t.fromSort
  have g := Thin.drop v d q
  have z := q.ren Nat.pred
  rw [Thin.lower] at z
  exact ⟨_, _, z, .refl, g⟩

theorem dropLeft (v : Valid P .only Γ) (u : Valid P .only Δ)
    (h : Handles P (Γ ++ Δ) (m.ren (fun i => i + Γ.length)) (sort e)) :
    Handles P Δ m (sort e) := by
  induction Γ with
  | nil =>
    change Handles P Δ (m.ren id) (sort e) at h
    rwa [renId] at h
  | cons X Γ ih =>
    obtain ⟨_, x⟩ := ProductHead.previous (v.vars .zero)
    apply ih (valid x)
    refine dropOne (X := X) (validAppend (valid x) u) ?_
    rw [sh, ren_ren]
    exact h

end FrontierResearch.IdentityHead
