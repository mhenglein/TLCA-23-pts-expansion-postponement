import FrontierResearch.LambdaInputCriterion

namespace FrontierResearch.LiteralIdentity
open Tm Regular Uniqueness
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q : S}
  {a m n f g A B T U b v : Tm S} {i : Nat}

def I (e : S) : Tm S := lam (sort e) (var 0)
def F (e : S) : Tm S := pi (sort e) (sort e)

abbrev Marks := Nat → Bool

def up (k : Marks) : Marks
  | 0 => false
  | i+1 => k i

def hit (k : Marks) : Tm S → Bool
  | var i => k i
  | _ => false

/-- Eliminate calls to a marked variable. A bare occurrence becomes I. -/
def erase (e : S) (k : Marks) : Tm S → Tm S
  | var i => if k i then I e else var i
  | sort s => sort s
  | pi A B => pi (erase e k A) (erase e (up k) B)
  | lam A b => lam (erase e k A) (erase e (up k) b)
  | app f a => if hit k f then erase e k a else app (erase e k f) (erase e k a)

variable {k l : Marks} {ρ : Nat → Nat} {σ τ : Nat → Tm S}

theorem hitVar (d : hit k f = true) : ∃ i, f = var i ∧ k i = true := by
  cases f with
  | var => exact ⟨_, rfl, d⟩
  | _ => cases d

theorem contract (e : S) (k : Marks) (f a : Tm S) :
    Red (app (erase e k f) (erase e k a)) (erase e k (app f a)) := by
  by_cases h : hit k f = true
  · obtain ⟨i, rfl, z⟩ := hitVar h
    simp only [erase, hit, z, if_true]
    exact .beta
  · simp only [erase, if_neg h]
    exact .refl

theorem rename (e : S) (m : Tm S) (h : ∀ i, k i = l (ρ i)) :
    (erase e k m).ren ρ = erase e l (m.ren ρ) := by
  induction m generalizing k l ρ with
  | sort => rfl
  | var i =>
    simp only [erase, ren, h i]
    split <;> rfl
  | pi _ _ i j | lam _ _ i j =>
    have u : ∀ i, up k i = up l (under ρ i) := by
      rintro (_ | i)
      · rfl
      · exact h i
    simp only [erase, ren, i h, j u]
  | app f a i j =>
    have same : hit k f = hit l (f.ren ρ) := by cases f <;> first | rfl | exact h _
    simp only [erase, ren, same]
    split <;> simp only [ren, i h, j h]

theorem shift (e : S) (k : Marks) (m : Tm S) :
    (erase e k m).ren Nat.succ = erase e (up k) (m.ren Nat.succ) :=
  rename e m (fun _ => rfl)

/-- Supplying a marked head may create a new call. This is why the
    substitution law is a forward reduction rather than an equation. -/
theorem substitute (m : Tm S) (keep : ∀ i, k i = true → hit l (σ i) = true)
    (args : ∀ i, k i = false → Red (τ i) (erase e l (σ i))) :
    Red ((erase e k m).sub τ) (erase e l (m.sub σ)) := by
  induction m generalizing k l σ τ with
  | sort => exact .refl
  | var i =>
    by_cases u : k i = true
    · obtain ⟨_, w, z⟩ := hitVar (keep i u)
      simp only [erase, sub, u, w, z, if_true]
      exact .refl
    · simp only [erase, sub, if_neg u]
      exact args i (by simpa using u)
  | app f a i j =>
    by_cases u : hit k f = true
    · obtain ⟨i', rfl, w⟩ := hitVar u
      simp only [erase, sub, u, keep i' w, if_true]
      exact j keep args
    · change Red ((if hit k f then _ else _ : Tm S).sub τ) _
      rw [if_neg u]
      exact (Red.app (i keep args) (j keep args)).trans (contract _ _ _ _)
  | pi _ _ i j | lam _ _ i j =>
    have p : ∀ i, up k i = true → hit (up l) (lift σ i) = true := by
      rintro (_ | i) w
      · cases w
      · obtain ⟨_, y, z⟩ := hitVar (keep i w)
        rw [lift, y]; exact z
    have q : ∀ i, up k i = false → Red (lift τ i) (erase e (up l) (lift σ i)) := by
      rintro (_ | i) w
      · exact .refl
      · rw [lift, lift, ← shift]
        exact (args i w).ren _
    first | exact .pi (i keep args) (j p q) | exact .lam (i keep args) (j p q)

theorem plug (e : S) (k : Marks) (B a : Tm S) :
    Red ((erase e (up k) B).inst (erase e k a)) (erase e k (B.inst a)) := by
  apply substitute
  · rintro (_ | i) w
    · cases w
    · exact w
  · rintro (_ | i) h
    · exact .refl
    · change k i = false at h
      simp only [single, erase, h, Bool.false_eq_true, if_false]
      exact .refl

theorem reduce (e : S) (k : Marks) (d : Red m n) :
    Red (erase e k m) (erase e k n) := by
  induction d generalizing k with
  | refl => exact .refl
  | trans _ _ i j => exact (i k).trans (j k)
  | beta => exact Red.beta.trans (plug e k _ _)
  | pi _ _ i j => exact .pi (i k) (j (up k))
  | lam _ _ i j => exact .lam (i k) (j (up k))
  | @app f g a b r _ i j =>
    by_cases u : hit k f = true
    · obtain ⟨_, rfl, _⟩ := hitVar u
      cases NF.var.frozen r
      simp only [erase, u, if_true]
      exact j k
    · rw [erase, if_neg u]
      exact (Red.app (i k) (j k)).trans (contract _ _ _ _)

end FrontierResearch.LiteralIdentity
