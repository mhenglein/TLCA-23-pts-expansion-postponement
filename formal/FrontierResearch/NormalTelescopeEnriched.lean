import FrontierResearch.NormalTelescope

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}

/-- Ordinary typing with formation explicit at both lambda and application. -/
inductive Plus (P : Spec S) : List (Tm S) → Tm S → Tm S → Prop where
  | ax {s t : S} : P.ax s t → Plus P [] (sort s) (sort t)
  | start {Γ : List (Tm S)} {A : Tm S} {s : S} : Plus P Γ A (sort s) → Plus P (A :: Γ) (var 0) (sh A)
  | wk {Γ : List (Tm S)} {m T A : Tm S} {s : S} : Plus P Γ m T → Plus P Γ A (sort s) →
      Plus P (A :: Γ) (sh m) (sh T)
  | prod {Γ : List (Tm S)} {A B : Tm S} {s t u : S} : Plus P Γ A (sort s) → Plus P (A :: Γ) B (sort t) →
      P.rule s t u → Plus P Γ (pi A B) (sort u)
  | abs {Γ : List (Tm S)} {A b B : Tm S} {s t u : S} : Plus P Γ A (sort s) → Plus P (A :: Γ) B (sort t) →
      P.rule s t u → Plus P (A :: Γ) b B → Plus P Γ (lam A b) (pi A B)
  | app {Γ : List (Tm S)} {f a A B : Tm S} {s t u : S} : Plus P Γ A (sort s) → Plus P (A :: Γ) B (sort t) →
      P.rule s t u → Plus P Γ f (pi A B) → Plus P Γ a A → Plus P Γ (app f a) (B.inst a)
  | conv {Γ : List (Tm S)} {m B A : Tm S} {s : S} : Plus P Γ m B → Plus P Γ A (sort s) →
      Conv B A → Plus P Γ m A

theorem Plus.forget (h : Plus P Γ m T) : D P Γ m T := by
  induction h with
  | ax x => exact .ax x
  | start _ i => exact .start i
  | wk _ _ i j => exact .wk i j
  | prod _ _ r i j => exact .prod i j r
  | abs _ _ r _ i j k => exact .abs k (.prod i j r)
  | app _ _ _ _ _ _ _ i j => exact .app i j
  | conv _ _ c i j => exact .conv rfl i j c

structure FitsMap (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  ax : ∀ {s t}, P.ax s t → Plus P Δ (sort s) (sort t)
  get : ∀ {i A}, Lookup Γ i A → Plus P Δ (σ i) (A.sub σ)

theorem FitsMap.up (x : FitsMap P Γ Δ σ) (d : Plus P Δ (A.sub σ) (sort s)) :
    FitsMap P (A :: Γ) (A.sub σ :: Δ) (lift σ) where
  ax g := .wk (x.ax g) d
  get g := by
    cases g with
    | zero => rw [sub_ren_succ]; exact .start d
    | succ l => rw [sub_ren_succ]; exact .wk (x.get l) d

theorem FitsMap.tail (x : FitsMap P (A :: Γ) Δ σ) :
    FitsMap P Γ Δ (NormalTelescope.tail σ) where
  ax := x.ax
  get g := by
    have h := x.get (.succ g)
    rwa [sub_ren] at h

theorem Plus.map (h : Plus P Γ m T) (x : FitsMap P Γ Δ σ) :
    Plus P Δ (m.sub σ) (T.sub σ) := by
  induction h generalizing Δ σ with
  | ax a => exact x.ax a
  | start => exact x.get .zero
  | wk _ _ i _ => unfold sh; rw [sub_ren, sub_ren]; exact i x.tail
  | prod _ _ r i j => exact .prod (i x) (j (x.up (i x))) r
  | abs _ _ r _ i j k => exact .abs (i x) (j (x.up (i x))) r (k (x.up (i x)))
  | app _ _ r _ _ i j u v =>
    rw [sub_inst]
    exact .app (i x) (j (x.up (i x))) r (u x) (v x)
  | conv _ _ c i j => exact .conv (i x) (j x) (convSub c σ)

theorem Plus.available (h : Plus P Γ m T) :
    (∀ {s t}, P.ax s t → Plus P Γ (sort s) (sort t)) ∧
    ∀ {i A}, Lookup Γ i A → Plus P Γ (var i) A := by
  have add {Γ : List (Tm S)} {A : Tm S} {s} (d : Plus P Γ A (sort s))
      (v : (∀ {s t}, P.ax s t → Plus P Γ (sort s) (sort t)) ∧
        ∀ {i A}, Lookup Γ i A → Plus P Γ (var i) A) :
      (∀ {s t}, P.ax s t → Plus P (A :: Γ) (sort s) (sort t)) ∧
        ∀ {i T}, Lookup (A :: Γ) i T → Plus P (A :: Γ) (var i) T := by
    refine ⟨fun g => .wk (v.1 g) d, ?_⟩
    intro i T l
    cases l with
    | zero => exact .start d
    | succ g => exact .wk (v.2 g) d
  induction h with
  | ax => exact ⟨fun r => .ax r, fun l => by cases l⟩
  | start d i => exact add d i
  | wk _ d _ j => exact add d j
  | prod _ _ _ i _ | abs _ _ _ _ i _ _ | app _ _ _ _ _ i _ _ _ | conv _ _ _ i _ => exact i

theorem Plus.inst (h : Plus P (A :: Γ) m T) (x : Plus P Γ a A) :
    Plus P Γ (m.inst a) (T.inst a) := by
  refine h.map (σ := single a) ⟨x.available.1, ?_⟩
  intro i U l
  cases l with
  | zero => rw [← Tm.inst, inst_ren_succ]; exact x
  | succ g => rw [← Tm.inst, inst_ren_succ]; exact x.available.2 g

theorem Plus.regular (h : Plus P Γ m T) :
    (∃ s, T = sort s) ∨ ∃ s, Plus P Γ T (sort s) := by
  induction h with
  | ax | prod => exact .inl ⟨_, rfl⟩
  | start d => exact .inr ⟨_, .wk d d⟩
  | wk _ y i _ =>
    rcases i with ⟨_, rfl⟩ | ⟨_, t⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, .wk t y⟩
  | abs x y r => exact .inr ⟨_, .prod x y r⟩
  | app _ y _ _ a => exact .inr ⟨_, y.inst a⟩
  | conv _ y => exact .inr ⟨_, y⟩

theorem Plus.beneath (y : Plus P (A :: Γ) B T) (x : Plus P Γ X (sort s)) (z : Plus P Γ A (sort t)) :
    Plus P (sh A :: X :: Γ) (B.ren (under Nat.succ)) (T.ren (under Nat.succ)) := by
  let σ := fun i => (var (S := S) (i+1))
  have g : FitsMap P Γ (X :: Γ) σ := by
    refine ⟨fun h => .wk (x.available.1 h) x, ?_⟩
    intro i U l
    unfold σ
    rw [← ren_as_sub]
    exact .wk (x.available.2 l) x
  have a := z.map g
  have m := y.map (g.up a)
  have e : lift σ = (fun i => var (under Nat.succ i)) := by funext i; cases i <;> rfl
  rw [e, ← ren_as_sub, ← ren_as_sub] at m
  rw [← ren_as_sub] at m
  exact m

theorem Plus.form (h : Plus P Γ (pi A B) T) :
    ∃ s t u, Plus P Γ A (sort s) ∧ Plus P (A :: Γ) B (sort t) ∧ P.rule s t u := by
  generalize eq : pi A B = m at h
  induction h generalizing A B with
  | prod x y r => cases eq; exact ⟨_, _, _, x, y, r⟩
  | @wk _ m _ _ _ _ z i _ =>
    cases m with
    | pi =>
      cases eq
      obtain ⟨_, _, _, x, y, r⟩ := i rfl
      exact ⟨_, _, _, .wk x z, y.beneath z x, r⟩
    | _ => cases eq
  | conv _ _ _ i _ => exact i eq
  | _ => cases eq

theorem enrich (h : D P Γ m T) : Plus P Γ m T := by
  induction h with
  | ax x => exact .ax x
  | start _ i => exact .start i
  | wk _ _ i j => exact .wk i j
  | prod _ _ r i j => exact .prod i j r
  | abs _ _ i j =>
    obtain ⟨_, _, _, x, y, r⟩ := j.form
    exact .abs x y r i
  | app _ _ i j =>
    rcases i.regular with ⟨_, e⟩ | ⟨_, d⟩
    · cases e
    obtain ⟨_, _, _, x, y, r⟩ := d.form
    exact .app x y r i j
  | conv _ _ _ c i j => exact .conv i j c
  | reduce h => cases h

end FrontierResearch.NormalTelescope
