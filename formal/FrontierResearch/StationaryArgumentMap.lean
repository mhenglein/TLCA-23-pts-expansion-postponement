import FrontierResearch.StationaryArgument

namespace FrontierResearch.StationaryArgument
open Tm DelayedTree BareResult
universe u
variable {S : Type u} {σ τ : Nat → Tm S} {a T U : Tm S} {k l : Nat}

/-- Even slots carry the variables in arbitrary low images. Odd slots
    name the high images. Thus the second substitution has inert images
    everywhere, even if a low image contains a new beta redex. -/
theorem factor (h : ∀ i, k ≤ i → Inert (σ i)) :
    ∃ δ ε, Keeps k 0 δ ∧ (∀ i, Inert (ε i)) ∧ ∀ i, (δ i).sub ε = σ i := by
  let δ := fun i => if k ≤ i then var (2*i+1) else (σ i).ren (2*·)
  let ε := fun i => if i%2 = 1 ∧ k ≤ i/2 then σ (i/2) else var (i/2)
  refine ⟨δ,ε,?_,?_,?_⟩
  · exact fun i g => ⟨_,Nat.zero_le _,if_pos g⟩
  · intro i
    unfold ε
    split
    · rename_i q; exact h _ q.2
    · exact variableImage _
  · intro i
    unfold δ
    split
    · rename_i g
      change ε (2*i+1) = _
      unfold ε
      rw [if_pos (by omega),show (2*i+1)/2 = i by omega]
    · rw [sub_ren]
      have t : (fun i => ε (2*i)) = var := by
        funext j
        unfold ε
        rw [if_neg (by omega),show 2*j/2 = j by omega]
      rw [t,sub_id]

theorem mixed (h : Stable (some k) T) (p : ∀ i, k ≤ i → Inert (σ i))
    (r : Red (T.sub σ) U) : U = T.sub σ := by
  obtain ⟨δ,ε,f,g,q⟩ := factor p
  have u : (T.sub δ).sub ε = T.sub σ := by rw [sub_sub,funext q]
  rw [← u] at r ⊢
  exact stationary (h δ f) g r

/-- Earlier images must remain inert after any later level map.
    The indices below the source level impose no obligations. -/
def Safe (k l : Nat) (σ : Nat → Tm S) :=
  ∀ τ, Keeps l 0 τ → ∀ i, k ≤ i → Inert ((σ i).sub τ)

theorem initial (h : ∀ i, Inert (σ i)) : Safe 0 0 σ := by
  intro τ g i _
  obtain ⟨ρ,rfl⟩ := MarkedStop.keepsVars g
  rw [← ren_as_sub]
  exact (h i).ren ρ

theorem Safe.up (p : Safe k l σ) : Safe (k+1) (l+1) (lift σ) := by
  intro τ g
  rintro (_|i) t
  · cases t
  rw [lift,sub_ren]
  exact p _ (fun i u => g (i+1) (Nat.succ_le_succ u)) _ (Nat.le_of_succ_le_succ t)

theorem Safe.stable (p : Safe k l σ) (h : Stable (some k) T) :
    Stable (some l) (T.sub σ) := by
  intro τ g U r
  rw [sub_sub] at r ⊢
  exact mixed h (p _ g) r

/-- Checking a low image before later substitution would be too weak.
    Its free variable can still turn into a function at level one. -/
theorem later (e : S) :
    Inert (app (var 0) (sort e)) ∧ ¬ Stable (some 1) (app (var 0) (sort e)) := by
  refine ⟨ofNormal (.app .var .sort (by intro _ _ h; cases h)) (by intro _ _ h; cases h),?_⟩
  intro h
  let τ := single (lam (sort e) (sort e))
  have p : Keeps 1 0 τ := by
    rintro (_|i) t
    · cases t
    · exact ⟨i,Nat.zero_le _,rfl⟩
  have q : Red ((app (var 0) (sort e)).sub τ) (sort e) := .beta (b := sort e)
  cases h τ p q

end FrontierResearch.StationaryArgument
