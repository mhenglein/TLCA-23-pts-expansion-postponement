import FrontierResearch.HeadFrame

namespace FrontierResearch.Demand
open Tm TwinStream HeadFrame WeakHead
universe u
variable {S : Type u} {m n f b a A B X Y : Tm S} {ρ : Nat → Nat} {σ : Nat → Tm S}
  {i j : Nat}

/-- Some occurrence of the variable has at least one argument.
    This includes annotations and occurrences under other binders. -/
def Uses (i : Nat) : Tm S → Prop
  | var _ | sort _ => False
  | app f a => f = var i ∨ Uses i f ∨ Uses i a
  | lam A b | pi A b => Uses i A ∨ Uses (i+1) b

private theorem varRen (h : m.ren ρ = var j) : ∃ i, ρ i = j ∧ m = var i := by
  cases m with
  | var i => exact ⟨i, Tm.var.inj h, rfl⟩
  | _ => cases h

theorem fromRen (h : Uses j (m.ren ρ)) : ∃ i, ρ i = j ∧ Uses i m := by
  induction m generalizing ρ j with
  | var | sort => cases h
  | app f a u v =>
    rcases h with e | h | h
    · obtain ⟨i,p,q⟩ := varRen e
      exact ⟨i,p,Or.inl q⟩
    · obtain ⟨i,p,q⟩ := u h
      exact ⟨i,p,Or.inr (Or.inl q)⟩
    · obtain ⟨i,p,q⟩ := v h
      exact ⟨i,p,Or.inr (Or.inr q)⟩
  | lam A b u v | pi A b u v =>
    rcases h with h | h
    · obtain ⟨i,p,q⟩ := u h
      exact ⟨i,p,Or.inl q⟩
    · obtain ⟨_|i,p,q⟩ := v h
      · cases p
      exact ⟨i,Nat.succ.inj p,Or.inr q⟩

private theorem varSub (h : m.sub σ = var j) : ∃ i, σ i = var j ∧ m = var i := by
  cases m with
  | var i => exact ⟨i,h,rfl⟩
  | _ => cases h

/-- If the images contain no call of j, the function position in the
    substituted term comes from a free variable mapped to j itself. -/
theorem fromSub (h : Uses j (m.sub σ)) (free : ∀ i, ¬ Uses j (σ i)) :
    ∃ i, σ i = var j ∧ Uses i m := by
  induction m generalizing σ j with
  | var i => exact False.elim (free i h)
  | sort => cases h
  | app f a u v =>
    rcases h with e | h | h
    · obtain ⟨i,p,q⟩ := varSub e
      exact ⟨i,p,Or.inl q⟩
    · obtain ⟨i,p,q⟩ := u h free
      exact ⟨i,p,Or.inr (Or.inl q)⟩
    · obtain ⟨i,p,q⟩ := v h free
      exact ⟨i,p,Or.inr (Or.inr q)⟩
  | lam A b u v | pi A b u v =>
    rcases h with h | h
    · obtain ⟨i,p,q⟩ := u h free
      exact ⟨i,p,Or.inl q⟩
    · have k : ∀ i, ¬ Uses (j+1) (lift σ i) := by
        rintro (_ | i) h
        · cases h
        obtain ⟨l,p,q⟩ := fromRen (m := σ i) (ρ := Nat.succ) h
        cases Nat.succ.inj p
        exact free i q
      obtain ⟨_|i,p,q⟩ := v h k
      · cases p
      obtain ⟨l,g,e⟩ := varRen (m := σ i) (ρ := Nat.succ) p
      cases Nat.succ.inj g
      exact ⟨i,e,Or.inr q⟩

theorem lifted (h : Uses 0 (b.sub (lift σ))) : Uses 0 b := by
  have k : ∀ i, ¬ Uses 0 (lift σ i) := by
    rintro (_ | i) h
    · cases h
    obtain ⟨_,p,_⟩ := fromRen (m := σ i) (ρ := Nat.succ) h
    cases p
  obtain ⟨_|i,p,q⟩ := fromSub h k
  · exact q
  obtain ⟨_,p,_⟩ := varRen (m := σ i) (ρ := Nat.succ) p
  cases p

/-- A finite record. A used binder also stores the first product
    of its annotation, with another record for that product. -/
inductive Safe : Tm S → Prop where
  | var {k : Nat} : Safe (var k)
  | sort {s : S} : Safe (sort s)
  | app {f a : Tm S} : Safe f → Safe a → Safe (app f a)
  | pi {A B : Tm S} : Safe A → Safe B → Safe (pi A B)
  | idle {A b : Tm S} : Safe A → Safe b → (¬ Uses 0 b) → Safe (lam A b)
  | live {A b X Y : Tm S} : Safe A → Safe b → Head A (pi X Y) → Safe (pi X Y) → Safe (lam A b)

theorem Safe.ren (r : Safe m) (ρ : Nat → Nat) : Safe (m.ren ρ) := by
  induction r generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | app _ _ u v => exact .app (u _) (v _)
  | pi _ _ u v => exact .pi (u _) (v _)
  | idle _ _ k u v =>
    refine .idle (u _) (v _) (fun h => k ?_)
    obtain ⟨_|_,e,q⟩ := fromRen h
    · exact q
    · cases e
  | live _ _ h _ u v w => exact .live (u _) (v _) (h.ren ρ) (w _)

private theorem up (g : ∀ i, Safe (σ i)) : ∀ i, Safe (lift σ i)
  | 0 => .var
  | i+1 => (g i).ren Nat.succ

theorem Safe.sub (r : Safe m) (g : ∀ i, Safe (σ i)) : Safe (m.sub σ) := by
  induction r generalizing σ with
  | var => exact g _
  | sort => exact .sort
  | app _ _ u v => exact .app (u g) (v g)
  | pi _ _ u v => exact .pi (u g) (v (up g))
  | idle _ _ k u v => exact .idle (u g) (v (up g)) (fun h => k (lifted h))
  | live _ _ h _ u v w => exact .live (u g) (v (up g)) (mapHead h σ) (w g)

theorem Safe.inst (r : Safe b) (g : Safe a) : Safe (b.inst a) := by
  apply r.sub
  rintro (_ | _)
  · exact g
  · exact .var

theorem Safe.step (r : Safe m) (s : Step m n) : Safe n := by
  induction s with
  | root =>
    cases r with
    | app h g =>
      cases h with
      | idle _ p _ | live _ p _ _ => exact p.inst g
  | left _ ih =>
    cases r with
    | app h g => exact .app (ih h) g

theorem Safe.head (r : Safe m) (s : Head m n) : Safe n := by
  induction s with
  | nil => exact r
  | cons t _ ih => exact ih (r.step t)

end FrontierResearch.Demand
