import FrontierResearch.SortInputsDevelopment

namespace FrontierResearch.SortInputs
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalReturn (one tr start reduce)
open Demand (Uses)
open LambdaInput (Cofinal)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q t : S}
  {A B L Y T U V f g c a d m n z w : Tm S} {σ : Nat → Tm S} {i j : Nat} {k l : Nat → Bool}

theorem singleOrdinary (x : R P Γ a A) (v : NF a) (t : Fits a A) :
    Ordinary P (A :: Γ) Γ one (single a) where
  map := by
    have d := Subject.sound x
    refine ⟨valid d, ?_⟩
    intro i T l
    cases l with
    | zero => rw [← inst, inst_ren_succ]; exact d
    | succ u => rw [← inst, inst_ren_succ]; exact (valid d).vars u
  nf := by
    rintro (_|i)
    · exact v
    · exact .var
  plain := by
    rintro (_|i) z
    · cases z
    · intro _ _ e; cases e
  fits l e := by
    cases l with
    | zero => rw [← inst, inst_ren_succ]; exact t
    | succ => cases e

theorem chainAdvance (q : Nat) (v : Ordinary P Γ Δ k σ) (d : D P Γ m T) :
    Red (Delay.advance q (tr k σ m)) (tr k σ (Delay.advance q m)) := by
  induction q generalizing m with
  | zero => exact .refl
  | succ q i =>
    exact (Budget.mapRed q (chainDevelop v d)).trans (i (Subject.parallel d (Par.id _).triangle))

theorem chainCover (v : Ordinary P Γ Δ k σ) (d : D P Γ m T) (r : Red (m.sub σ) n) :
    ∃ U, Red m U ∧ Red n (tr k σ U) := by
  obtain ⟨q, p⟩ := Parallel.count r
  exact ⟨_, Budget.later (Nat.zero_le q) m, (Delay.bound p).trans
    ((Budget.mapRed q (start k σ m)).trans (chainAdvance q v d))⟩

/-- Two requests for sorted products. The first fixes the ordinary
    comparison, the second supplies an R derivation below the cover.
    Their domains may differ even when the argument stays fixed. -/
theorem chainCofinal (x : R P Γ a A) (v : NF a) (h : Fits a A)
    (c : Cofinal P Γ (pi A B)) : Cofinal P Γ (B.inst a) := by
  obtain ⟨_, _, r, y⟩ := c .refl
  obtain ⟨_, B', rfl, l, w⟩ := r.pi_inv
  obtain ⟨_, g⟩ := codomain y
  have u := singleOrdinary (.reduce rfl x l) v (h.red l)
  apply LambdaInput.Cofinal.back (T := B'.inst a) _ (w.sub (single a))
  intro V d
  obtain ⟨U, z, p⟩ := chainCover u (Subject.sound g) d
  obtain ⟨_, _, t, m⟩ := c (.pi l (w.trans z))
  obtain ⟨_, _, rfl, e, q⟩ := t.pi_inv
  obtain ⟨_, j⟩ := codomain m
  have f := chainSingle (.reduce rfl x (l.trans e)) (h.red (l.trans e))
  exact ⟨_, _, p.trans (reduce one (single a) q), (chainTyped j f).sort⟩

theorem identity (t : Whole i L) (n : NF L) (x : R P Γ (lam L (var 0)) A)
    (c : Cofinal P Γ (pi A B)) : Cofinal P Γ (B.inst (lam L (var 0))) := by
  obtain ⟨Y, _, r, y, _⟩ := Repair.generation x
  have p := Pair.varInv y .zero
  cases (n.ren Nat.succ).frozen p
  cases (NF.pi n (n.ren Nat.succ)).frozen r
  exact chainCofinal x (.lam n .var) (.first n (by simp [Uses]) t) c

end FrontierResearch.SortInputs
