import FrontierResearch.SortInputsTrack

namespace FrontierResearch.SortInputs
open Tm Regular
open NormalTelescope (prod)
open NormalReturn (one weaken beneath tr up marked shift start plug reduce markedRen)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p s t : S}
  {A B C T U V f g b a d m n z w : Tm S} {σ : Nat → Tm S} {ρ : Nat → Nat} {i j o : Nat}
  {k l : Nat → Bool}

structure ChainEnv (P : Spec S) (Γ Δ : List (Tm S)) (k : Nat → Bool)
    (σ : Nat → Tm S) : Prop where
  valid : Valid P .only Δ
  vars : ∀ {i A}, Lookup Γ i A → R P Δ (σ i) (tr k σ A)
  track : ∀ {i A}, Lookup Γ i A → k i = true → Fits (σ i) (tr k σ A)

theorem ChainEnv.extend (v : ChainEnv P Γ Δ k σ) (d : R P Δ (tr k σ A) (sort s)) :
    ChainEnv P (A :: Γ) (tr k σ A :: Δ) (up k) (lift σ) where
  valid := v.valid.extend d
  vars h := by
    cases h with
    | zero => rw [← shift]; exact .start d
    | succ h => rw [← shift]; exact .wk (v.vars h) d
  track h e := by
    cases h with
    | zero => cases e
    | succ h =>
      rw [← shift]
      exact (v.track h e).up

theorem ChainEnv.tail (v : ChainEnv P (A :: Γ) Δ k σ) :
    ChainEnv P Γ Δ (fun i => k (i+1)) (fun i => σ (i+1)) where
  valid := v.valid
  vars h := by
    have x := v.vars (.succ h)
    rwa [weaken] at x
  track h e := by
    have x := v.track (.succ h) e
    rwa [weaken] at x

def Output (P : Spec S) (Δ : List (Tm S)) (m T : Tm S) (r : Bool) : Prop :=
  ∃ U, End T U ∧ R P Δ m U ∧ (r = true → Fits m U)

theorem Output.project {r : Bool} (o : Output P Δ m T r) (h : Red T V) :
    Output P Δ m V r := by
  obtain ⟨_, u, x, w⟩ := o
  obtain ⟨_, v, g⟩ := u.project h
  exact ⟨_, v, .reduce rfl x g, fun k => (w k).red g⟩

theorem Output.sort {r : Bool} (o : Output P Δ m (Tm.sort s) r) : R P Δ m (Tm.sort s) := by
  obtain ⟨_, u, x, _⟩ := o
  cases u.red.fromSort
  exact x

theorem chainTyped (d : R P Γ m T) (v : ChainEnv P Γ Δ k σ) :
    Output P Δ (tr k σ m) (tr k σ T) (marked k m) := by
  induction d generalizing Δ k σ with
  | ax h => exact ⟨_, .same, v.valid.sorts h, by intro e; cases e⟩
  | start => exact ⟨_, .same, v.vars .zero, v.track .zero⟩
  | @wk Γ m T _ _ _ _ i _ =>
    rw [weaken, weaken, ← markedRen m (ρ := Nat.succ) (k := fun n => k (n+1))
      (l := k) (fun _ => rfl)]
    exact i v.tail
  | prod _ _ r i j =>
    have x := (i v).sort
    exact ⟨_, .same, .prod x (j (v.extend x)).sort r, by intro e; cases e⟩
  | abs _ _ i j =>
    have y := (j v).sort
    obtain ⟨_, _, h, t, r⟩ := Pair.form y
    obtain ⟨_, u, x, _⟩ := i (v.extend h)
    exact ⟨_, .pi u, .abs x (.prod h (u.sorting t) r), by intro e; cases e⟩
  | @app Γ f a A B _ _ i j =>
    obtain ⟨_, t, x, h⟩ := i v
    obtain ⟨C, rfl, l⟩ := t.product
    obtain ⟨V, z, y, _⟩ := j v
    have g : Red (pi (tr k σ A) C) (pi V C) := .pi z.red .refl
    have w : R _ _ _ (pi V C) := .reduce rfl x g
    have b := l.sub (single (tr k σ a))
    rw [tr, marked]
    apply Output.project _ (plug k σ B a)
    cases e : marked k f with
    | false => exact ⟨_, b, .app w y, by intro p; cases p⟩
    | true =>
      obtain ⟨_, m, u, t⟩ := follow ((h e).red g) w y
      exact ⟨_, b.compose m, u, fun _ => t⟩
  | reduce _ _ r i => exact (i v).project (reduce k σ r)
  | conv h => cases h

theorem chainSingle (x : R P Γ a A) (h : Fits a A) :
    ChainEnv P (A :: Γ) Γ one (single a) where
  valid := valid x
  vars y := by
    cases y with
    | zero => rw [beneath]; exact x
    | succ u => rw [beneath]; exact (valid x).vars u
  track y e := by
    cases y with
    | zero => rw [beneath]; exact h
    | succ => cases e

end FrontierResearch.SortInputs
