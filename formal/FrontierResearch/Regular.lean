import FrontierResearch.Rules

namespace FrontierResearch
open Tm
universe u
variable {S : Type u} {P : Spec S} {k : Mode} {Γ Δ : List (Tm S)}
  {m T A B : Tm S} {s : S}

namespace Regular

/-- The domain alone can be recovered before proving weakening under binders. -/
theorem domain (h : Has P k Γ (pi A B) T) : ∃ s, Has P k Γ A (sort s) := by
  generalize e : pi A B = m at h
  induction h generalizing A B with
  | prod ha _ _ => cases e; exact ⟨_, ha⟩
  | @wk _ m _ _ _ _ hx ih _ =>
    cases m with
    | pi C D =>
      change pi A B = pi _ _ at e
      cases e
      obtain ⟨s, hs⟩ := ih rfl
      exact ⟨s, .wk hs hx⟩
    | _ => cases e
  | conv _ _ _ _ ih _ | reduce _ _ _ ih => exact ih e
  | _ => cases e

inductive Lookup : List (Tm S) → Nat → Tm S → Prop
  | zero {A Ξ} : Lookup (A :: Ξ) 0 (A.ren Nat.succ)
  | succ {X Ξ i A} : Lookup Ξ i A → Lookup (X :: Ξ) (i+1) (A.ren Nat.succ)

structure Valid (P : Spec S) (k : Mode) (Γ : List (Tm S)) : Prop where
  sorts : ∀ {s t}, P.ax s t → Has P k Γ (sort s) (sort t)
  vars : ∀ {i A}, Lookup Γ i A → Has P k Γ (var i) A

theorem Valid.extend (v : Valid P k Γ) (ha : Has P k Γ A (sort s)) : Valid P k (A :: Γ) where
  sorts h := .wk (v.sorts h) ha
  vars h := by
    cases h with
    | zero => exact .start ha
    | succ g => exact .wk (v.vars g) ha

theorem valid (h : Has P k Γ m T) : Valid P k Γ := by
  induction h with
  | ax => exact ⟨fun h => .ax h, fun h => by cases h⟩
  | start ha ih => exact ih.extend ha
  | wk _ ha ih _ => exact ih.extend ha
  | prod _ _ _ ih _ | app _ _ ih _ | conv _ _ _ _ ih _ | reduce _ _ _ ih => exact ih
  | abs _ _ _ ih => exact ih

structure MapTo (P : Spec S) (k : Mode) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  valid : Valid P k Δ
  vars : ∀ {i A}, Lookup Γ i A → Has P k Δ (σ i) (A.sub σ)

variable {σ : Nat → Tm S}

structure Laws (S : Type u) : Prop where
  shift : ∀ (b : Tm S) σ, (b.ren Nat.succ).sub (lift σ) = (b.sub σ).ren Nat.succ
  tail : ∀ (b : Tm S) σ, (b.ren Nat.succ).sub σ = b.sub (fun n => σ (n+1))
  inst : ∀ (b a : Tm S) σ, (b.inst a).sub σ = (b.sub (lift σ)).inst (a.sub σ)
  beta : ∀ {a b : Tm S}, Red a b → ∀ σ, Red (a.sub σ) (b.sub σ)
  cancel : ∀ (b a : Tm S), (b.ren Nat.succ).inst a = b
  ren : ∀ (b : Tm S) ρ, b.ren ρ = b.sub (fun n => var (ρ n))

variable (L : Laws S)
include L

theorem extend (v : MapTo P k Γ Δ σ) (ha : Has P k Δ (A.sub σ) (sort s)) :
    MapTo P k (A :: Γ) (A.sub σ :: Δ) (lift σ) where
  valid := v.valid.extend ha
  vars h := by
    cases h with
    | zero => rw [L.shift]; exact .start ha
    | succ g => rw [L.shift]; exact .wk (v.vars g) ha

theorem tail (v : MapTo P k (A :: Γ) Δ σ) :
    MapTo P k Γ Δ (fun i => σ (i+1)) where
  valid := v.valid
  vars h := by
    have hh := v.vars (.succ h)
    rwa [L.tail] at hh

theorem convSub (h : Conv A B) (σ : Nat → Tm S) : Conv (A.sub σ) (B.sub σ) := by
  induction h with
  | red r => exact .red (L.beta r σ)
  | symm _ i => exact .symm i
  | trans _ _ i j => exact .trans i j

theorem transport (h : Has P k Γ m T) (v : MapTo P k Γ Δ σ) :
    Has P k Δ (m.sub σ) (T.sub σ) := by
  induction h generalizing Δ σ with
  | ax a => exact v.valid.sorts a
  | start => exact v.vars .zero
  | wk _ _ i _ => rw [L.tail, L.tail]; exact i (tail L v)
  | prod _ _ r i j => exact .prod (i v) (j (extend L v (i v))) r
  | abs _ _ i j =>
    obtain ⟨_, ha⟩ := domain (j v)
    exact .abs (i (extend L v ha)) (j v)
  | app _ _ i j => rw [L.inst]; exact .app (i v) (j v)
  | conv e _ _ c i j => exact .conv e (i v) (j v) (convSub L c σ)
  | reduce e _ r i => exact .reduce e (i v) (L.beta r σ)

theorem instantiate (hb : Has P k (A :: Γ) B T) (ha : Has P k Γ m A) :
    Has P k Γ (B.inst m) (T.inst m) := by
  refine transport L hb (σ := single m) ⟨valid ha, ?_⟩
  intro i U h
  cases h with
  | zero => rw [← Tm.inst, L.cancel]; exact ha
  | succ h => rw [← Tm.inst, L.cancel]; exact (valid ha).vars h

theorem below {X} (hb : Has P k (A :: Γ) m B) (hx : Has P k Γ X (sort s)) :
    Has P k (A.ren Nat.succ :: X :: Γ) (m.ren (under Nat.succ)) (B.ren (under Nat.succ)) := by
  let σ : Nat → Tm S := fun n => var (n+1)
  have e : (fun n => (var (under Nat.succ n) : Tm S)) = lift σ := by
    funext n
    cases n <;> rfl
  have v : Valid P k (A :: Γ) := valid hb
  have va : ∃ t, Has P k Γ A (sort t) := by
    generalize eq : A :: Γ = Ξ at hb
    clear v
    induction hb with
    | ax => cases eq
    | start h | wk _ h => cases eq; exact ⟨_, h⟩
    | prod _ _ _ i _ | app _ _ i _ | conv _ _ _ _ i _ | reduce _ _ _ i => exact i eq
    | abs _ _ _ j => exact j eq
  obtain ⟨t, ht⟩ := va
  have w : MapTo P k Γ (X :: Γ) σ := by
    refine ⟨(valid hx).extend hx, ?_⟩
    intro i U g
    change Has _ _ _ _ (U.sub (fun n => var (Nat.succ n)))
    rw [← L.ren]
    exact .wk ((valid hx).vars g) hx
  have hA : Has P k (X :: Γ) (A.sub σ) (sort t) := by
    unfold σ
    rw [← L.ren]
    exact .wk ht hx
  rw [L.ren A, L.ren m, L.ren B, e]
  exact transport L hb (extend L w hA)

theorem codomain (h : Has P k Γ (pi A B) T) : ∃ t, Has P k (A :: Γ) B (sort t) := by
  generalize e : pi A B = m at h
  induction h generalizing A B with
  | prod _ hb _ => cases e; exact ⟨_, hb⟩
  | @wk _ m _ _ _ _ hx ih _ =>
    cases m with
    | pi C D =>
      change pi A B = pi _ _ at e
      cases e
      obtain ⟨t, ht⟩ := ih rfl
      exact ⟨t, below L ht hx⟩
    | _ => cases e
  | conv _ _ _ _ ih _ | reduce _ _ _ ih => exact ih e
  | _ => cases e

theorem regular (h : D P Γ m A) : (∃ s, A = sort s) ∨ ∃ s, D P Γ A (sort s) := by
  induction h with
  | ax | prod => exact .inl ⟨_, rfl⟩
  | start ha => exact .inr ⟨_, .wk ha ha⟩
  | wk _ ha ih _ =>
    rcases ih with ⟨s, rfl⟩ | ⟨s, hs⟩
    · exact .inl ⟨s, rfl⟩
    · exact .inr ⟨s, .wk hs ha⟩
  | abs _ hp => exact .inr ⟨_, hp⟩
  | app _ ha ih _ =>
    rcases ih with ⟨_, bad⟩ | ⟨_, hp⟩
    · cases bad
    obtain ⟨t, ht⟩ := codomain L hp
    exact .inr ⟨t, instantiate L ht ha⟩
  | conv _ _ ha _ => exact .inr ⟨_, ha⟩
  | reduce bad => cases bad

end Regular
end FrontierResearch
