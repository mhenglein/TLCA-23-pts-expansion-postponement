import FrontierResearch.Disjoint

namespace FrontierResearch.Slot
open Tm Regular Uniqueness Spines Diagonal Disjoint
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {U K T V f a b : Tm S} {args rest : List (Tm S)} {i : Nat}

/-- The open type of the binder after the first n products of K.
    The codomain of this last product is unrestricted. -/
inductive At : Tm S → Nat → Tm S → Prop
  | here {U T : Tm S} : At (.pi U T) 0 U
  | later {A B U : Tm S} {n : Nat} : At B n U → At (.pi A B) (n+1) U

/-- Recover the last domain as an instance, without expanding to it. -/
theorem recover {σ : Nat → Tm S} (slot : At K args.length U)
    (types : ∀ {W}, D P Γ f W → Conv W (K.sub σ))
    (call : D P Γ (app (feed f args) a) T) :
    ∃ τ W, D P Γ a W ∧ Conv (U.sub τ) W := by
  induction args generalizing f K σ with
  | nil =>
    cases slot with
    | here =>
      cases view call with
      | app k g _ => exact ⟨σ, _, g, (piParts (types k).symm).1⟩
  | cons x xs ih =>
    cases slot with
    | @later A B _ _ tail =>
      refine ih (σ := fun n => ((lift σ n).inst x)) (f := app f x) tail ?_ call
      intro W d
      cases view d with
      | app h _ c =>
        have p := (piParts (types h)).2
        have q := convSub p (single x)
        rw [sub_sub] at q
        exact c.symm.trans q

theorem identityType (d : D P Γ (lam K (var 0)) T) : Conv T (pi K (K.ren Nat.succ)) := by
  cases view d with
  | abs k _ c =>
    cases view k with
    | varAt l p =>
      cases l
      exact c.symm.trans (piCod K p.symm)

/-- The actual identity call entails the instance equation. -/
theorem receives (slot : At K args.length U) (l : Lookup Γ i K)
    (d : D P Γ (app (feed (var i) args) (lam K (var 0))) T) :
    ∃ τ, Conv (U.sub τ) (pi K (K.ren Nat.succ)) := by
  have types : ∀ {W}, D P Γ (var i) W → Conv W (K.sub var) := by
    intro W v
    rw [sub_id]
    exact uniqueHead (i := i) .var v ((valid d).vars l)
  obtain ⟨τ, _, g, p⟩ := recover slot types d
  exact ⟨τ, p.trans (identityType g)⟩

/-- Lookup through a list of younger declarations shifts once more
    for the declaration of u itself. -/
def shift (d : Nat) := fun i : Nat => i + (d+1)

theorem underBinders (Δ Ξ : List (Tm S)) (U : Tm S) :
    Lookup (Δ ++ U :: Ξ) Δ.length (U.ren (shift Δ.length)) := by
  induction Δ with
  | nil => exact .zero
  | cons h _ ih =>
    have v := Lookup.succ (X := h) ih
    rw [ren_ren] at v
    exact v

private theorem slotContains (slot : At K rest.length U) (ρ : Nat → Nat) (d : Nat) :
    Contains (K.ren ρ) (word rest) (U.ren (shift d)) := by
  induction rest generalizing K ρ with
  | nil =>
    cases slot with
    | here =>
      apply Contains.dom
      have e : ((U.ren (shift d)).sub (fun i => var (ρ (i - (d+1))))) = U.ren ρ := by
        rw [sub_ren, ren_as_sub U]
        simp only [shift, Nat.add_sub_cancel]
      exact e ▸ Contains.leaf (V := U.ren (shift d)) (fun i => var (ρ (i - (d+1))))
  | cons _ _ ih =>
    cases slot with
    | later tail => exact .cod (ih tail (under ρ))

theorem contains (slot : At K rest.length U) {τ : Nat → Tm S}
    (eq : Conv (U.sub τ) (pi K (K.ren Nat.succ))) (d : Nat) (b : Tm S) :
    ∃ σ, Contains ((U.ren (shift d)).sub σ) (word (b :: rest)) (U.ren (shift d)) := by
  refine ⟨fun i => τ (i - (d+1)), ?_⟩
  rw [sub_ren]
  simp only [shift, Nat.add_sub_cancel]
  exact .conv eq (.cod (slotContains slot _ d))

/-- The open and concrete calls can use different contexts. No
    restrictions on the earlier arguments in either call. -/
private theorem shifted {L : Tm S} (slot : At K args.length U) (l : Lookup Γ i K)
    (concrete : D P Γ (app (feed (var i) args) (lam K (var 0))) T)
    (arity : rest.length = args.length)
    (generic : D P (Δ ++ U :: Ξ)
      (app (feed (var Δ.length) (b :: rest)) (var Δ.length)) V)
    (p : Red (U.ren (shift Δ.length)) L) (n : Nat) : Full (copies (word (b :: rest)) n) L := by
  obtain ⟨_, eq⟩ := receives slot l concrete
  obtain ⟨σ, x⟩ := contains (rest := rest) (arity.symm ▸ slot) eq Δ.length b
  have u := underBinders Δ Ξ U
  have c := Chain.variables (args := b :: rest) u u generic
  exact repeatFull c x p n

/-- Pull back the repeated product path to the original open domain. -/
theorem repeated {L : Tm S} (slot : At K args.length U) (l : Lookup Γ i K)
    (concrete : D P Γ (app (feed (var i) args) (lam K (var 0))) T)
    (arity : rest.length = args.length)
    (generic : D P (Δ ++ U :: Ξ)
      (app (feed (var Δ.length) (b :: rest)) (var Δ.length)) V)
    (p : Red U L) (n : Nat) : Full (copies (word (b :: rest)) n) L := by
  have v := shifted slot l concrete arity generic (p.ren _) n
  have h := v.ren (fun i => i - (Δ.length+1))
  rw [ren_ren] at h
  simp only [shift, Nat.add_sub_cancel] at h
  exact (Spines.renId L) ▸ (show Full _ (L.ren id) from h)

theorem incompatible {L : Tm S} (slot : At K args.length U) (l : Lookup Γ i K)
    (concrete : D P Γ (app (feed (var i) args) (lam K (var 0))) T)
    (arity : rest.length = args.length) (p : Red U L) (normal : ∀ {X}, Red L X → X = L) :
    ¬ D P (Δ ++ U :: Ξ) (app (feed (var Δ.length) (b :: rest)) (var Δ.length)) V := by
  intro generic
  obtain ⟨_, r, h⟩ := repeated slot l concrete arity generic p (height L + 1)
  have long (n : Nat) : n ≤ (copies (word (b :: rest)) n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ _ ih =>
      rw [copies, List.length_append, Nat.add_comm (word (b :: rest)).length]
      exact Nat.add_le_add ih (by simp [word])
  rw [normal r] at h
  exact Nat.not_succ_le_self _ (Nat.le_trans (long _) (bound h))

end FrontierResearch.Slot
