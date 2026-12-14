import FrontierResearch.UpperCallTester

namespace FrontierResearch.UpperCall
open Tm Regular
open Spines (Test Safe Future)
open FirstGap (Upper Lower)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)} {e p q s : S} {A B X T U V : Tm S}
  {a b c d f g h m r w : Tm S} {σ : Nat → Tm S} {ρ : Nat → Nat} {i l : Nat}

/-- Failure at one actual argument, retaining the independent induction
    for the product. Only the remaining list is lower. -/
def Front (P : Spec S) :=
  ∀ {Γ f a A B s}, Valid P .only Γ → Upper P Γ f (pi A B) →
    Safe P (Lower P) Γ (pi A B) (sort s) → Upper P Γ a A →
    Test P (Lower P) Γ (app f a) (B.inst a)

structure Env (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  ok : Valid P .only Δ
  vars : ∀ {i A}, Lookup Γ i A → D P Δ (σ i) (A.sub σ) ∧ Safe P (Upper P) Δ (σ i) (A.sub σ)

theorem Env.map (e : Env P Γ Δ σ) : MapTo P .ordinary Γ Δ σ where
  valid := ⟨fun h => Subject.sound (e.ok.sorts h), fun h => Subject.sound (e.ok.vars h)⟩
  vars h := (e.vars h).1

theorem Env.move (e : Env P Γ Δ σ) (w : Future P Δ Ξ ρ) :
    Env P Γ Ξ (fun i => (σ i).ren ρ) where
  ok := w.valid
  vars h := by
    rw [← ren_sub]
    exact ⟨w.ordinary (e.vars h).1, (e.vars h).2.move w⟩

theorem Env.tail (e : Env P (A :: Γ) Δ σ) : Env P Γ Δ (fun i => σ (i+1)) where
  ok := e.ok
  vars h := by
    have p := e.vars (.succ h)
    rwa [sub_ren] at p

theorem Env.up (e : Env P Γ Δ σ)
    (ha : D P Γ A (sort s)) (r : Red (A.sub σ) X) (hx : R P Δ X (sort s)) :
    Env P (A :: Γ) (X :: Δ) (lift σ) where
  ok := e.ok.extend hx
  vars h := by
    have w : Future P Δ (X :: Δ) Nat.succ :=
      ⟨e.ok.extend hx, fun g => .wk g (Subject.sound hx), fun g => .wk g hx⟩
    cases h with
    | zero =>
      rw [sub_ren_succ]
      have c := Conv.symm (Conv.red (r.ren Nat.succ))
      exact ⟨.conv rfl (.start (Subject.sound hx)) (w.ordinary (transport ha e.map)) c,
        (variableSafe (.start hx)).change c⟩
    | succ l =>
      rw [sub_ren_succ]
      exact ⟨w.ordinary (e.vars l).1, (e.vars l).2.move w⟩

def plug (σ : Nat → Tm S) (a : Tm S) := fun i => (lift σ i).inst a

theorem plugSub (b a : Tm S) (σ : Nat → Tm S) :
    b.sub (plug σ a) = (b.sub (lift σ)).inst a := by
  rw [inst, sub_sub]; rfl

theorem Env.plugging (e : Env P Γ Δ σ) (d : D P Δ a (A.sub σ))
    (g : Safe P (Upper P) Δ a (A.sub σ)) : Env P (A :: Γ) Δ (plug σ a) where
  ok := e.ok
  vars h := by
    cases h with
    | zero =>
      rw [plugSub, sub_ren_succ, inst_ren_succ]
      exact ⟨d, g⟩
    | succ l =>
      rw [plugSub, sub_ren_succ, inst_ren_succ]
      simp only [plug, lift, inst_ren_succ]
      exact e.vars l

def Good (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∀ ⦃Δ σ⦄, Env P Γ Δ σ → Test P (Lower P) Δ (m.sub σ) (T.sub σ)

theorem Good.safe (g : Good P Γ m T) (e : Env P Γ Δ σ) :
    Safe P (Lower P) Δ (m.sub σ) (T.sub σ) := by
  intro Ξ ρ w
  rw [ren_sub, ren_sub]
  exact g (e.move w)

theorem atSort (g : Good P Γ m (sort s)) (e : Env P Γ Δ σ)
    (r : Red (m.sub σ) U) : ∃ V, Red U V ∧ R P Δ V (sort s) := by
  obtain ⟨_, _, p, q, h⟩ := (g e).empty r
  change Red (sort s) _ at q
  rw [q.fromSort] at h
  exact ⟨_, p, h⟩

end FrontierResearch.UpperCall
