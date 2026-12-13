import FrontierResearch.TypeChange

namespace FrontierResearch.ChangeSubst
open Tm Regular TypeChange
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B X Y T U m n a b : Tm S} {s t : S} {σ : Nat → Tm S}

inductive Context (P : Spec S) : List (Tm S) → List (Tm S) → Prop
  | same {Ξ} : Context P Ξ Ξ
  | cons {Ξ Ψ L M p} : Context P Ξ Ψ → Change L M → R P Ψ M (sort p) →
      Context P (L :: Ξ) (M :: Ψ)

theorem Context.narrow (e : Context P Γ Δ) : Application.Narrow P Γ Δ := by
  induction e with
  | same => exact .same
  | cons _ c k i => exact .cons i c.red k

theorem Context.lookup {i} (e : Context P Γ Δ) (x : Lookup Γ i A) :
    ∃ X, Lookup Δ i X ∧ Change A X := by
  induction e generalizing i A with
  | same => exact ⟨_, x, .same _⟩
  | cons _ c _ ih =>
    cases x with
    | zero => exact ⟨_, .zero, c.ren _⟩
    | succ l =>
      obtain ⟨_, k, p⟩ := ih l
      exact ⟨_, .succ k, p.ren _⟩

private theorem atSort (d : ∃ U, Change (sort s) U ∧ R P Γ m U) :
    R P Γ m (sort s) := by
  obtain ⟨_, c, g⟩ := d
  rwa [c.red.fromSort] at g

/-- Change the subject and declarations together. Use the product
    premise twice at a lambda, with the original and new codomains. -/
theorem advance (d : R P Γ m T) (c : Change m n) (e : Context P Γ Δ) :
    ∃ U, Change T U ∧ R P Δ n U := by
  induction d generalizing Δ n with
  | ax h =>
    cases c
    exact ⟨_, .sort, (e.narrow.validTarget (valid (.ax h))).sorts h⟩
  | start h =>
    cases c
    obtain ⟨_, l, g⟩ := e.lookup .zero
    exact ⟨_, g, (e.narrow.validTarget (valid (.start h))).vars l⟩
  | wk _ hx i _ =>
    obtain ⟨_, p, rfl⟩ := c.pull
    cases e with
    | same =>
      obtain ⟨_, g, w⟩ := i p .same
      exact ⟨_, g.ren _, .wk w hx⟩
    | cons v _ k =>
      obtain ⟨_, g, w⟩ := i p v
      exact ⟨_, g.ren _, .wk w k⟩
  | prod _ _ rule i j =>
    cases c with
    | pi x y =>
      have h := atSort (i x e)
      exact ⟨_, .sort, .prod h (atSort (j y (.cons e x h))) rule⟩
  | @abs _ A b B _ _ _ i j =>
    cases c with
    | lam x y =>
      have p := atSort (j (.pi x (.same B)) e)
      obtain ⟨_, h⟩ := domain p
      obtain ⟨_, u, g⟩ := i y (.cons e x h)
      exact ⟨_, .pi x u, .abs g (atSort (j (.pi x u) e))⟩
  | app df da i j =>
    cases c with
    | app x y =>
      obtain ⟨_, p, g⟩ := i x e
      cases p with
      | pi l w =>
        obtain ⟨_, u, h⟩ := j y e
        obtain ⟨_, r, t⟩ := Conv.join ((Conv.red l.red).symm.trans (.red u.red))
        exact ⟨_, w.inst y, .app (.reduce rfl g (.pi r .refl)) (.reduce rfl h t)⟩
    | hit r tree =>
      have v := e.narrow.validTarget (valid df)
      obtain ⟨_, l, h⟩ := tree.restore v (Subject.reduction (Subject.sound (.app df da)) r)
      exact ⟨_, .tree l .leaf, h⟩
  | reduce _ _ r i =>
    obtain ⟨_, p, g⟩ := i c e
    obtain ⟨_, q, t⟩ := p.project r
    exact ⟨_, q, .reduce rfl g t⟩
  | conv bad => cases bad

theorem preserves (c : Change T U) (d : R P Γ T (sort s)) : R P Γ U (sort s) :=
  atSort (advance d c .same)

theorem move (c : Change A X) (x : R P Γ X (sort s)) (d : R P (A :: Γ) B (sort t)) :
    R P (X :: Γ) B (sort t) := atSort (advance d (.same _) (.cons .same c x))

structure Images (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  ok : Valid P .only Δ
  get : ∀ {i A}, Lookup Γ i A → ∃ X, Change (A.sub σ) X ∧ R P Δ (σ i) X

private theorem Images.tail (e : Images P (A :: Γ) Δ σ) :
    Images P Γ Δ (fun i => σ (i+1)) where
  ok := e.ok
  get l := by
    have g := e.get (.succ l)
    rwa [sub_ren _ Nat.succ] at g

private theorem Images.up (e : Images P Γ Δ σ) (h : R P Δ (A.sub σ) (sort s)) :
    Images P (A :: Γ) (A.sub σ :: Δ) (lift σ) where
  ok := e.ok.extend h
  get l := by
    cases l with
    | zero =>
      rw [sub_ren_succ]
      exact ⟨_, .same _, .start h⟩
    | succ l =>
      obtain ⟨_, p, v⟩ := e.get l
      rw [sub_ren_succ]
      exact ⟨_, p.ren _, .wk v h⟩

/-- The product premise is used at its original sort, including when
    several rules have the same inputs. -/
theorem replace (d : R P Γ m T) (e : Images P Γ Δ σ) :
    ∃ U, Change (T.sub σ) U ∧ R P Δ (m.sub σ) U := by
  induction d generalizing Δ σ with
  | ax h => exact ⟨_, .same _, e.ok.sorts h⟩
  | start => exact e.get .zero
  | wk _ _ i _ => rw [sub_ren _ Nat.succ, sub_ren _ Nat.succ]; exact i e.tail
  | prod _ _ rule i j =>
    have v := atSort (i e)
    exact ⟨_, .same _, .prod v (atSort (j (e.up v))) rule⟩
  | @abs _ A _ B _ _ _ i j =>
    have p : R P Δ (pi (A.sub σ) (B.sub (lift σ))) _ := atSort (j e)
    obtain ⟨_, h⟩ := domain p
    obtain ⟨_, c, g⟩ := i (e.up h)
    exact ⟨_, .pi (.same _) c, .abs g (preserves (.pi (.same _) c) p)⟩
  | @app _ _ a A B _ _ i j =>
    obtain ⟨_, c, g⟩ := i e
    change Change (pi (A.sub σ) (B.sub (lift σ))) _ at c
    cases c with
    | pi r t =>
      obtain ⟨_, l, h⟩ := j e
      obtain ⟨_, x, y⟩ := Conv.join ((Conv.red r.red).symm.trans (.red l.red))
      rw [sub_inst]
      exact ⟨_, t.inst (.same (a.sub σ)), .app (.reduce rfl g (.pi x .refl)) (.reduce rfl h y)⟩
  | reduce _ _ r i =>
    obtain ⟨_, p, g⟩ := i e
    obtain ⟨_, q, t⟩ := p.project (r.sub _)
    exact ⟨_, q, .reduce rfl g t⟩
  | conv bad => cases bad

theorem plug (c : Change A X) (d : R P (A :: Γ) b B) (h : R P Γ a X) :
    ∃ U, Change (B.inst a) U ∧ R P Γ (b.inst a) U := by
  apply replace d (σ := single a)
  refine ⟨valid h, ?_⟩
  intro i T l
  rw [← Tm.inst]
  cases l with
  | zero => rw [inst_ren_succ]; exact ⟨_, c, h⟩
  | succ g => rw [inst_ren_succ]; exact ⟨_, .same _, (valid h).vars g⟩

end FrontierResearch.ChangeSubst
