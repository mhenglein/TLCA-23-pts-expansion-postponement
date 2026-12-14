import FrontierResearch.LastCallTyping

namespace FrontierResearch.LastCall
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open NormalReturn (tr up marked call start notLambda)
open SortWitness (NoPi)
open Demand (Uses)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q s t : S}
  {A B L X Y T U W E f g b c a d m n z w : Tm S} {σ : Nat → Tm S} {i : Nat} {k l : Nat → Bool}

open Uniqueness (view)

/-- Ordinary typing is used only to compare developments. Substitution
    here is the usual simultaneous substitution, before any calls. -/
structure Ordinary (P : Spec S) (Γ Δ : List (Tm S)) (k : Nat → Bool)
    (σ : Nat → Tm S) : Prop where
  map : MapTo P .ordinary Γ Δ σ
  nf : ∀ i, NF (σ i)
  plain : ∀ i, k i = false → NonLam (σ i)
  fits : ∀ {i A}, Lookup Γ i A → k i = true → Fits (σ i) (A.sub σ)

theorem Ordinary.upward (v : Ordinary P Γ Δ k σ) (d : D P Γ A (sort s)) :
    Ordinary P (A :: Γ) (A.sub σ :: Δ) (up k) (lift σ) where
  map := Regular.extend v.map (transport d v.map)
  nf := by
    rintro (_|i)
    · exact .var
    · exact (v.nf i).ren _
  plain := by
    rintro (_|i) z
    · intro _ _ e; cases e
    · exact NonLam.ren (v.plain i z) _
  fits h e := by
    cases h with
    | zero => cases e
    | succ h =>
      rw [sub_ren_succ]
      exact (v.fits h e).rename _

theorem Fits.product {U : Tm S} (h : Fits f U) (c : Conv (pi A B) U) :
    ∃ X Y, Fits f (pi X Y) ∧ Red A X ∧ Red B Y := by
  obtain ⟨_, _, rfl, l, r⟩ := (h.normal.down c).pi_inv
  exact ⟨_, _, h, l, r⟩

/-- No restriction on the assigned type is needed after a non-lambda
    has been reached in the translation of this spine. -/
theorem spine (v : Ordinary P Γ Δ k σ) (d : D P Γ m T) (h : marked k m = true) :
    NonLam (tr k σ m) ∨ ∃ U, Fits (tr k σ m) U ∧ Conv (T.sub σ) U := by
  induction m generalizing T with
  | var i =>
    cases view d with
    | varAt l c => exact .inr ⟨_, v.fits l h, convSub c.symm σ⟩
  | app f a i _ =>
    cases view d with
    | @app _ _ L E _ x y c =>
      have kf : marked k f = true := h
      rw [tr, kf]
      rcases i x h with n | ⟨_, t, w⟩
      · rw [plain n]
        exact .inl (by intro _ _ e; cases e)
      obtain ⟨X, Y, z, p, q⟩ := t.product w
      have u (U : Tm S) (e : Y = U.ren Nat.succ) (b : Chain U) :
          ∃ W, Fits (call true (tr k σ f) (tr k σ a)) W ∧ Conv (T.sub σ) W := by
        rw [e] at q
        have r := q.sub (single (a.sub σ))
        change Red ((E.sub (lift σ)).inst (a.sub σ)) ((U.ren Nat.succ).inst (a.sub σ)) at r
        rw [inst_ren_succ, ← sub_inst] at r
        exact ⟨_, .rest b, (convSub c.symm σ).trans (.red r)⟩
      have g := Subject.reduction (transport x v.map) (start k σ f)
      generalize tr k σ f = m' at z u g ⊢
      cases z with
      | first _ _ l => exact .inr (u _ rfl l)
      | rest l =>
        cases l with
        | leaf _ g => exact (g .refl).elim
        | step _ _ b => exact .inr (u _ rfl b)
        | last _ ax _ by' =>
          have b := Subject.reduction (transport y v.map) (start k σ a)
          exact .inl (stop g b (SortWitness.transferPi ax (.symm (.red p)))
            (SortWitness.transferPi by' (.symm (.red q))))
  | _ => cases h

theorem split (v : Ordinary P Γ Δ k σ) (x : D P Γ f (pi A B))
    (y : D P Γ a A) (h : marked k f = true) (e : tr k σ f = lam L b) :
    (¬ Uses 0 b) ∨ NonLam (tr k σ a) := by
  rcases spine v x h with n | ⟨_, t, w⟩
  · exact (n e).elim
  obtain ⟨_, _, z, l, _⟩ := t.product w
  rw [e] at z
  cases z with
  | first _ u _ => exact .inl u
  | rest c =>
    cases c with
    | leaf _ p => exact (p .refl).elim
    | last _ p _ _ | step _ p _ =>
      have r : NoPi (A.sub σ) := SortWitness.transferPi p (.symm (.red l))
      exact .inr (notLambda r (Subject.reduction (transport y v.map) (start k σ a)))

end FrontierResearch.LastCall
