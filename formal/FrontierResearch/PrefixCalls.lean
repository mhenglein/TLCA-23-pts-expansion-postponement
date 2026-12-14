import FrontierResearch.DelayedTreeControl

namespace FrontierResearch.PrefixCalls
open Tm Regular BareResult DelayedTree
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m n a b A B T U X Y : Tm S} {s : S} {σ : Nat → Tm S} {k l : Nat}

/-- k counts the local variables still subject to arbitrary substitution.
    The rest of the output context is a prefix of parameters. -/
abbrev Round (k : Nat) (m n : Tm S) := AtLevel (some k) m n

inductive Walk (k : Nat) : Tm S → Tm S → Prop
  | nil {m : _} : Walk k m m
  | cons {m p n : _} : Round k m p → Walk k p n → Walk k m n

theorem Walk.single (c : Round k m n) : Walk k m n := .cons c .nil

theorem Walk.trans (c : Walk k m n) (d : Walk k n b) : Walk k m b := by
  induction c with
  | nil => exact d
  | cons p _ i => exact .cons p (i d)

theorem Walk.red (c : Walk k m n) : Red m n := by
  induction c with
  | nil => exact .refl
  | cons p _ i => exact p.reduction.trans i

theorem Walk.includes (c : Chain m n) (k : Nat) : Walk k m n := by
  induction c with
  | one p =>
    have d := AtLevel.sub (d₀ := none) (d₁ := some k) (σ := var) p trivial
    rw [sub_id,sub_id] at d
    exact .single d
  | trans _ _ i j => exact i.trans j

theorem Walk.sub (c : Walk k m n) (w : Keeps k l σ) : Walk l (m.sub σ) (n.sub σ) := by
  induction c with
  | nil => exact .nil
  | cons p _ i => exact .cons (AtLevel.sub p w) i

theorem Walk.project (c : Walk k m n) (r : Red m X) :
    ∃ Y, Walk k X Y ∧ Red n Y := by
  induction c generalizing X with
  | nil => exact ⟨_,.nil,r⟩
  | cons p _ i =>
    obtain ⟨_,g,t⟩ := p.project r
    obtain ⟨_,h,u⟩ := i t
    exact ⟨_,.cons g h,u⟩

private theorem ident (v : Valid P .only Γ) (k : Nat) :
    Environment (some k) P Γ Γ var (fun _ => True) where
  ok := v
  ordinary := (Images.identity v).ordinary
  get g _ := ⟨_,AtLevel.refl _ _,v.vars g⟩

theorem Walk.preserve (c : Walk k m n) (d : R P Γ m T) :
    ∃ U, Walk k T U ∧ R P Γ n U := by
  induction c generalizing T with
  | nil => exact ⟨_,.nil,d⟩
  | cons p _ i =>
    obtain ⟨_,q,h⟩ := scopedReplace d (ident (valid d) k) p
    obtain ⟨_,r,g⟩ := i h
    exact ⟨_,.cons q r,g⟩

theorem Walk.sorting (c : Walk k m n) (d : R P Γ m (sort s)) : R P Γ n (sort s) := by
  obtain ⟨_,p,g⟩ := c.preserve d
  rwa [p.red.fromSort] at g

/-- Send the old variable to the new variable. No external argument is used here. -/
private theorem update (c : Round k A Y) (v : R P Γ A (sort s)) :
    Environment (some (k+1)) P (A :: Γ) (Y :: Γ) var (fun _ => True) := by
  have y := (Walk.single c).sorting v
  have u := Subject.sound y
  refine ⟨(valid y).extend y,⟨(valid u).extend u,?_⟩,?_⟩
  · intro i T h
    rw [sub_id]
    cases h with
    | zero => exact .conv rfl (.start u) (.wk (Subject.sound v) u) (.symm (.red (c.reduction.ren _)))
    | succ g => exact .wk ((valid u).vars g) u
  · intro i T h _
    cases h with
    | zero =>
      exact ⟨_,c.ren (κ := Nat.succ) (fun _ => rfl) (fun _ _ => trivial)
        (Admits.shift (some k)),.start y⟩
    | succ g => exact ⟨_,AtLevel.refl _ _,.wk ((valid y).vars g) y⟩

/-- The newest variable stays local until it has received its argument. -/
theorem Walk.move (c : Walk k A Y) (d : R P (A :: Γ) b B) :
    ∃ U, Walk (k+1) B U ∧ R P (Y :: Γ) b U := by
  induction c generalizing B with
  | nil => exact ⟨_,.nil,d⟩
  | cons p _ i =>
    obtain ⟨_,h⟩ := ProductHead.previous d
    obtain ⟨_,q,g⟩ := scopedReplace d (update p h) (AtLevel.refl _ _)
    obtain ⟨_,r,w⟩ := i g
    exact ⟨_,.cons q r,w⟩

theorem Walk.substitute (c : Walk k A Y) (r : Red X Y)
    (d : R P (A :: Γ) b B) (h : R P Γ a X) :
    ∃ U, Walk k (B.inst a) U ∧ R P Γ (b.inst a) U := by
  obtain ⟨_,p,g⟩ := c.move d
  exact ⟨_,p.sub (Keeps.plug k a),instantiate g (.reduce rfl h r)⟩

private theorem within {f : Tm S → Tm S} (h : ∀ {a b}, Round k a b → Round l (f a) (f b))
    (c : Walk k m n) : Walk l (f m) (f n) := by
  induction c with
  | nil => exact .nil
  | cons p _ i => exact .cons (h p) i

private theorem binder (c : Round (k+1) m n) :
    Scoped (deeper (some k)) (lift var) (more (fun _ => True)) m n := by
  have s : more (fun _ => True) = (fun _ => True) := by funext i; cases i <;> rfl
  have v : lift (var : Nat → Tm S) = var := by funext i; cases i <;> rfl
  rw [s,v]; exact c

theorem Walk.app (c : Walk k m n) (d : Walk k a b) : Walk k (Tm.app m a) (Tm.app n b) :=
  (within (l := k) (f := fun x => Tm.app x a) (fun p => .app p (AtLevel.refl _ _)) c).trans
    (within (f := Tm.app n) (fun p => .app (AtLevel.refl _ _) p) d)

theorem Walk.lam (c : Walk k m n) (d : Walk (k+1) a b) :
    Walk k (Tm.lam m a) (Tm.lam n b) :=
  (within (l := k) (f := fun x => Tm.lam x a) (fun p => .lam p (binder (AtLevel.refl _ _))) c).trans
    (within (f := Tm.lam n) (fun p => .lam (AtLevel.refl _ _) (binder p)) d)

theorem Walk.pi (c : Walk k m n) (d : Walk (k+1) a b) :
    Walk k (Tm.pi m a) (Tm.pi n b) :=
  (within (l := k) (f := fun x => Tm.pi x a) (fun p => .pi p (binder (AtLevel.refl _ _))) c).trans
    (within (f := Tm.pi n) (fun p => .pi (AtLevel.refl _ _) (binder p)) d)

theorem Walk.contract (c : Walk k A T) (h : Stable (some k) T) (b a : Tm S) :
    Walk k (Tm.app (Tm.lam A b) a) (b.inst a) := by
  refine ((c.lam (.nil (m := b))).app (.nil (m := a))).trans (.single ?_)
  refine .useArg (AtLevel.refl _ T) h (AtLevel.refl _ a) ?_
  have eq : push var a = Tm.single a := by funext i; cases i <;> rfl
  rw [eq]
  exact Scoped.all _ (by rintro (_|i) <;> trivial) _

theorem Walk.atRoot (c : Walk 0 A T) (h : ∀ {U}, Red T U → U = T) (b a : Tm S) :
    Walk 0 (Tm.app (Tm.lam A b) a) (b.inst a) :=
  c.contract (Stable.top h) b a

end FrontierResearch.PrefixCalls
