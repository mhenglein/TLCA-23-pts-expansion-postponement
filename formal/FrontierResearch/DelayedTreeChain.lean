import FrontierResearch.DelayedTreeCall
import FrontierResearch.SortArgumentTest

namespace FrontierResearch.DelayedTree
open Tm TypeChange Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m n a b A B T U X Y : Tm S} {s t : S} {σ : Nat → Tm S} {K : Nat → Prop}

/-- Iterate the simultaneous operation. No transitivity of a single
    derivation of Cover is assumed. -/
inductive Chain : Tm S → Tm S → Prop
  | one {m n : _} : Cover m n → Chain m n
  | trans {m n u : _} : Chain m n → Chain n u → Chain m u

theorem Chain.refl (m : Tm S) : Chain m m := .one (Cover.refl m)

theorem Chain.red (c : Chain m n) : Red m n := by
  induction c with
  | one p => exact p.reduction
  | trans _ _ i j => exact i.trans j

theorem Chain.preserve (c : Chain m n) (d : R P Γ m T) :
    ∃ U, Chain T U ∧ R P Γ n U := by
  induction c generalizing T with
  | one p =>
    obtain ⟨_,x,y⟩ := DelayedTree.preserve p d
    exact ⟨_,.one x,y⟩
  | trans _ _ i j =>
    obtain ⟨_,x,y⟩ := i d
    obtain ⟨_,l,r⟩ := j y
    exact ⟨_,x.trans l,r⟩

theorem Chain.sorting (c : Chain m n) (d : R P Γ m (sort s)) : R P Γ n (sort s) := by
  obtain ⟨_,p,g⟩ := c.preserve d
  rwa [p.red.fromSort] at g

theorem Chain.project (c : Chain m n) (r : Red m X) :
    ∃ Y, Chain X Y ∧ Red n Y := by
  induction c generalizing X with
  | one p =>
    obtain ⟨_,g,t⟩ := p.project r
    exact ⟨_,.one g,t⟩
  | trans _ _ i j =>
    obtain ⟨_,x,y⟩ := i r
    obtain ⟨_,l,k⟩ := j y
    exact ⟨_,x.trans l,k⟩

theorem Chain.sub (c : Chain m n) (σ : Nat → Tm S) : Chain (m.sub σ) (n.sub σ) := by
  induction c with
  | one p => exact .one (Cover.sub p σ)
  | trans _ _ i j => exact i.trans j

/-- The intermediate declarations receive their original sort. -/
theorem Chain.move (c : Chain A Y) (d : R P (A :: Γ) b B) :
    ∃ U, Chain B U ∧ R P (Y :: Γ) b U := by
  induction c generalizing B with
  | one f =>
    obtain ⟨_,p⟩ := ProductHead.previous d
    obtain ⟨_,q,g⟩ := DelayedTree.move f .refl d (DelayedTree.sorting f p)
    exact ⟨_,.one q,g⟩
  | trans _ _ i j =>
    obtain ⟨_,x,y⟩ := i d
    obtain ⟨_,l,k⟩ := j y
    exact ⟨_,x.trans l,k⟩

theorem Chain.substitute (c : Chain A Y) (r : Red X Y)
    (d : R P (A :: Γ) b B) (h : R P Γ a X) :
    ∃ U, Chain (B.inst a) U ∧ R P Γ (b.inst a) U := by
  obtain ⟨_,p,g⟩ := c.move d
  exact ⟨_,p.sub (single a),instantiate g (.reduce rfl h r)⟩

private theorem within {f : Tm S → Tm S} (h : ∀ {a b}, Cover a b → Cover (f a) (f b))
    (c : Chain m n) : Chain (f m) (f n) := by
  induction c with
  | one p => exact .one (h p)
  | trans _ _ i j => exact i.trans j

private theorem binder (c : Cover m n) : Fits (lift var) (more (fun _ => True)) m n := by
  have k : more (fun _ => True) = (fun _ => True) := by funext i; cases i <;> rfl
  have v : lift (var : Nat → Tm S) = var := by funext i; cases i <;> rfl
  rw [k,v]; exact c

theorem Chain.app (c : Chain m n) (d : Chain a b) : Chain (Tm.app m a) (Tm.app n b) :=
  (within (f := fun x => Tm.app x a) (fun p => .app p (Cover.refl _)) c).trans
    (within (f := Tm.app n) (fun p => .app (Cover.refl _) p) d)

theorem Chain.lam (c : Chain m n) (d : Chain a b) : Chain (Tm.lam m a) (Tm.lam n b) :=
  (within (f := fun x => Tm.lam x a) (fun p => .lam p (binder (Cover.refl _))) c).trans
    (within (f := Tm.lam n) (fun p => .lam (Cover.refl _) (binder p)) d)

theorem Chain.pi (c : Chain m n) (d : Chain a b) : Chain (Tm.pi m a) (Tm.pi n b) :=
  (within (f := fun x => Tm.pi x a) (fun p => .pi p (binder (Cover.refl _))) c).trans
    (within (f := Tm.pi n) (fun p => .pi (Cover.refl _) (binder p)) d)

/-- No restriction on use of the parameter, even inside annotations. -/
theorem Chain.contract (c : Chain A T) (h : Fixed T) (b a : Tm S) :
    Chain (Tm.app (Tm.lam A b) a) (b.inst a) := by
  refine ((c.lam (.refl b)).app (.refl a)).trans (.one ?_)
  refine .useArg (Cover.refl T) h (Cover.refl a) ?_
  have eq : push var a = single a := by funext i; cases i <;> rfl
  rw [eq]
  exact Fits.all _ (by rintro (_|i) <;> trivial) _

def paths (S : Type u) : Probe.Paths S where
  rel := Chain
  refl := .refl _
  trans := Chain.trans
  app := Chain.app
  lam := Chain.lam
  pi := Chain.pi
  sub := Chain.sub
  red := Chain.red
  project := Chain.project

open Universal (Ω)
open PairWitness (hide)
open HeadCall (CanType)
open SortArgument (five)
universe v

/-- In the remaining five-node problem neither side may have a
    permitted route past its chosen contraction. -/
def Remaining (P : Spec S) (e : S) :=
  ∀ {Γ A b a I}, R P Γ (hide e A b a) (sort e) →
    R P Γ I (sort e) → Erasing.One I (b.inst a) →
    (∀ X Y, ¬ Chain (hide e A b a) (Tm.pi X Y)) →
    (∀ V, Red (b.inst a) V → ¬ Chain I V) →
    CanType P (hide e A b a :: Γ) (five e)

theorem restrict (e : S) (r : ContextInput.Rules P e) (out : ∀ {s t}, P.rule s t e → t = e) :
    SortArgument.Small P e ↔ Remaining P e := by
  constructor
  · exact fun h _ _ _ _ _ w i k _ _ => h w i k
  intro h Γ A b a I w i k
  apply Classical.byContradiction
  intro fail
  have f := (PairWitness.root e A b a).red
  apply fail
  apply h w i k
  · intro X Y c
    exact fail (SortArgument.fromProduct r out w f c.red (c.sorting w))
  · intro V l c
    have m := SortArgument.applyAtSort r w f
    unfold PairWitness.up at m
    rw [inst_ren_succ] at m
    have y := Has.reduce rfl m (l.ren Nat.succ)
    have s := (valid y).sorts r.ax
    exact fail ⟨_,.abs (.wk y s) (.prod s (.wk (.wk (c.sorting i) w) s) (r.rule _))⟩

theorem universal : (∀ (I : Type v) (H : Spec I), EP H) ↔ Remaining Ω none :=
  SortArgument.smallCriterion.trans
    (restrict _ ContextForce.rules (fun j => (DisjointProduct.ruleFresh j).mpr rfl))

theorem diagonal : EP Delay.P ↔ Remaining Delay.P () :=
  SortArgument.singleSmall.trans (restrict _ ⟨trivial,fun _ => trivial⟩ (fun _ => rfl))

end FrontierResearch.DelayedTree
