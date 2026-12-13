import FrontierResearch.ExtraArgument.Fixed.Seven
import FrontierResearch.SortWitness

/-! Ordinary normal types in an arbitrary PTS. A normal argument which
    is not a lambda creates no redex on substitution into a normal type. -/
namespace FrontierResearch.ExtraArgument.Fixed
open Tm Regular Uniqueness
universe u
variable {I : Type u} {P : Spec I} {Γ : List (Tm I)} {s t : I}
  {m n f a A B X Y : Tm I} {σ : Nat → Tm I}

def NonLam (m : Tm I) := ∀ {A b}, m ≠ lam A b

inductive NF : Tm I → Prop where
  | var {i} : NF (.var i)
  | sort {s : I} : NF (.sort s)
  | pi {A B : Tm I} : NF A → NF B → NF (.pi A B)
  | lam {A b : Tm I} : NF A → NF b → NF (.lam A b)
  | app {f a : Tm I} : NF f → NF a → NonLam f → NF (.app f a)

theorem NF.frozen (h : NF m) (d : Red m n) : n = m := by
  induction h generalizing n with
  | @var i => exact d.preserve (Q := fun a => a = Tm.var i) (by rintro _ _ rfl p; cases p; rfl) rfl
  | sort => exact d.fromSort
  | pi _ _ i j =>
    obtain ⟨_,_,rfl,l,k⟩ := d.pi_inv
    rw [i l, j k]
  | lam _ _ i j =>
    obtain ⟨_,_,rfl,l,k⟩ := Root.fromLam d
    rw [i l, j k]
  | app _ _ p i j =>
    obtain ⟨_,_,l,k,rfl | ⟨_,_,rfl,_⟩⟩ := Root.fromApp d
    · rw [i l, j k]
    · exact (p (i l).symm).elim

theorem NF.down (h : NF m) (c : Conv n m) : Red n m := by
  obtain ⟨_,l,k⟩ := c.join
  rwa [h.frozen k] at l

theorem NonLam.ren (x : NonLam m) (ρ : Nat → Nat) : NonLam (m.ren ρ) := by
  cases m with
  | lam => exact (x rfl).elim
  | _ => intro _ _ h; cases h

theorem NF.ren (h : NF m) (ρ : Nat → Nat) : NF (m.ren ρ) := by
  induction h generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | pi _ _ i j => exact .pi (i _) (j _)
  | lam _ _ i j => exact .lam (i _) (j _)
  | app _ _ k i j => exact .app (i _) (j _) (k.ren _)

def Passive (σ : Nat → Tm I) := ∀ i, NF (σ i) ∧ NonLam (σ i)

theorem Passive.lifted (h : Passive σ) : Passive (lift σ) := by
  rintro (_ | i)
  · exact ⟨.var, by intro _ _ l; cases l⟩
  · exact ⟨(h i).1.ren _, NonLam.ren (h i).2 _⟩

theorem NonLam.sub (x : NonLam m) (h : Passive σ) : NonLam (m.sub σ) := by
  cases m with
  | var i => exact (h i).2
  | lam => exact (x rfl).elim
  | _ => intro _ _ a; cases a

theorem NF.sub (t : NF m) (h : Passive σ) : NF (m.sub σ) := by
  induction t generalizing σ with
  | var => exact (h _).1
  | sort => exact .sort
  | pi _ _ i j => exact .pi (i h) (j h.lifted)
  | lam _ _ i j => exact .lam (i h) (j h.lifted)
  | app _ _ k i j => exact .app (i h) (j h) (k.sub h)

theorem NF.inst (h : NF m) (v : NF a) (k : NonLam a) : NF (m.inst a) := by
  apply h.sub
  rintro (_ | i)
  · exact ⟨v,k⟩
  · exact ⟨.var, by intro _ _ l; cases l⟩

private theorem rigid (x : SortWitness.NoPi m) (y : SortWitness.NoSort m)
    (l : R P Γ m (Tm.sort s)) (k : D P Γ m (Tm.sort t)) : R P Γ m (Tm.sort t) := by
  have eq := SortWitness.same x y (Subject.sound l) k (.red .refl)
  cases eq
  exact l

/-- No functionality assumption. A sorted normal term can recover every
    ordinary sort at exactly the same syntax. -/
theorem NF.retype (h : NF m) (l : R P Γ m (Tm.sort s)) (k : D P Γ m (Tm.sort t)) :
    R P Γ m (Tm.sort t) := by
  induction h generalizing Γ s t with
  | sort =>
    cases view k with
    | ax a c => cases sortEq c; exact (valid l).sorts a
  | pi _ _ i j =>
    obtain ⟨_,_,a,b,_⟩ := Pair.form l
    cases view k with
    | prod x y w c =>
      cases sortEq c
      exact .prod (i a x) (j b y) w
  | lam => exact (SortPaths.noLambda k).elim
  | var =>
    apply rigid _ _ l k
    · intro _ _ p; cases NF.var.frozen p
    · intro _ p; cases NF.var.frozen p
  | app f a z _ _ =>
    have h := NF.app f a z
    apply rigid _ _ l k
    · intro _ _ p; cases h.frozen p
    · intro _ p; cases h.frozen p

end FrontierResearch.ExtraArgument.Fixed
