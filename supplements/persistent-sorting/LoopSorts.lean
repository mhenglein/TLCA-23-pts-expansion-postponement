import LoopCofinal

/-! Ordinary sortings of any term convertible to a C018 stage
    can be recovered cofinally in any extension of the one-sort rules. -/

namespace FrontierResearch.LoopCofinal
open Tm Regular Uniqueness
open Guard (changeSort)
open Delay (advance)
universe u
variable {S : Type u} {Q : Spec S} {Γ : List (Tm S)}
  {m v A B X Y T : Tm S} {e p q : S}

/-- From an application keep the function. From a lambda keep the body.
    This test follows the written syntax, without any contractions. -/
inductive EndsAtVariable : Tm S → Prop where
  | var {i} : EndsAtVariable (.var i)
  | app {f a} : EndsAtVariable f → EndsAtVariable (.app f a)
  | lam {A b} : EndsAtVariable b → EndsAtVariable (.lam A b)

theorem EndsAtVariable.unique (x : EndsAtVariable m) (g : D Q Γ m A)
    (h : D Q Γ m B) : Conv A B := by
  induction x generalizing Γ A B with
  | var =>
    cases view g with
    | varAt a u =>
      cases view h with
      | varAt b v =>
        cases lookupEq a b
        exact u.symm.trans v
  | app _ i =>
    cases view g with
    | app c _ u =>
      cases view h with
      | app d _ v =>
        exact u.symm.trans ((convSub (piParts (i c d)).2 _).trans v)
  | lam _ i =>
    cases view g with
    | abs c _ u =>
      cases view h with
      | abs d _ v => exact u.symm.trans ((piCod _ (i c d)).trans v)

/-- Products and literal sorts permit more than one sorting. -/
inductive Shape : Tm S → Prop where
  | sort {e : S} : Shape (.sort e)
  | pi {A B : Tm S} : Shape A → Shape B → Shape (.pi A B)
  | term {m : Tm S} : EndsAtVariable m → Shape m

theorem Shape.retype (h : Shape m) (r : R Q Γ m (Tm.sort p)) (d : D Q Γ m (Tm.sort q)) :
    R Q Γ m (Tm.sort q) := by
  induction h generalizing Γ p q with
  | sort =>
    cases view d with
    | ax u v =>
      cases sortEq v
      exact (valid r).sorts u
  | pi _ _ i j =>
    obtain ⟨_,_,l,k,_⟩ := Pair.form r
    cases view d with
    | prod u v w c =>
      cases sortEq c
      exact .prod (i l u) (j k v) w
  | term t =>
    cases sortEq (t.unique (Subject.sound r) d)
    exact r

theorem EndsAtVariable.ren (h : EndsAtVariable m) (ρ : Nat → Nat) :
    EndsAtVariable (m.ren ρ) := by
  induction h generalizing ρ with
  | var => exact .var
  | app _ i => exact .app (i _)
  | lam _ i => exact .lam (i _)

theorem Shape.ren (h : Shape m) (ρ : Nat → Nat) : Shape (m.ren ρ) := by
  induction h generalizing ρ with
  | sort => exact .sort
  | pi _ _ i j => exact .pi (i _) (j _)
  | term t => exact .term (t.ren _)

def copy (e : S) := changeSort (fun _ : Unit => e)

theorem Layers.shape {t : Loop.Term} (h : Layers t) (e : S) : Shape (copy e t) := by
  induction h with
  | here g =>
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := g.parts
    exact .term (.app (.app (.app (.lam (.lam (.app (.app .var)))))))
  | next _ i =>
    simp only [copy,Loop.frame,Loop.arr,Loop.pow,Loop.s,changeSort,Guard.renames] at *
    exact .pi (.pi (.pi i (i.ren _)) .sort) (.term (.app .var))

theorem devCopy (e : S) (m : Loop.Term) : dev (copy e m) = copy e (dev m) := by
  unfold copy
  induction m with
  | var | sort => rfl
  | lam _ _ i j | pi _ _ i j => simp only [changeSort,dev,i,j]
  | app f a i j =>
    cases f with
    | lam A b =>
      simp only [changeSort,dev] at i ⊢
      rw [(Tm.lam.inj i).2,j,Guard.instanceEq]
    | _ => simp only [changeSort,dev] at i ⊢; first | rw [i,j] | rw [j]

theorem advanceCopy (e : S) (k : Nat) (m : Loop.Term) :
    advance k (copy e m) = copy e (advance k m) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [advance,devCopy,ih]
    rfl

/-- No functionality or uniqueness of sorts is required, and the
    ordinary sorting can be given on any convertible representative. -/
theorem recoverSort (ax : Q.ax e e) (ru : Q.rule e e e)
    (g : Valid Q .only Γ) (i : Nat) (c : Conv m (copy e (DemandTest.W i)))
    (d : D Q Γ m (sort q)) (r : Red m v) :
    ∃ w, Red v w ∧ R Q Γ w (sort q) := by
  obtain ⟨x,h⟩ := stage i
  obtain ⟨z,l,b⟩ := ((Conv.red r).symm.trans
    (c.trans (.red (Guard.reduces (fun _ => e) h.path)))).join
  obtain ⟨k,u⟩ := Parallel.count b
  have j : Red z (advance k (copy e x)) := Delay.bound u
  rw [advanceCopy] at j
  obtain ⟨w,t,s,n⟩ := h.cover k
  have path : Red v (copy e w) := l.trans (j.trans (Guard.reduces _ t))
  have y : R Q [] (copy e w) (sort e) :=
    FiniteTable.translate (fun _ => e) (fun _ => ax) (fun _ => ru) s
  exact ⟨_,path,(n.shape e).retype (NormalTelescope.anywhere y g)
    (Subject.reduction d (r.trans path))⟩

end FrontierResearch.LoopCofinal
