import FrontierResearch.BlockedCalls.Product.Specialize

namespace FrontierResearch.BlockedCalls.Product
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
open WrappedCalls.Projection WrappedCalls.Descent
open FrontierResearch.Loop (Term s arr)
open Delay (P)
open WrappedCalls.Checks (base)
variable {m n f g a b L X Y A B T U V Z : Term} {Γ : List Term}
  {σ τ : Nat → Term} {i : Nat}


/-- A single change of a closed subterm, anywhere, even under a binder.
    This has just one beta contraction inside the third lambda. -/
inductive Switch : Term → Term → Prop
  | atGen : Switch waitGen gen
  | left {f g a : Term} : Switch f g → Switch (app f a) (app g a)
  | right {f a b : Term} : Switch a b → Switch (app f a) (app f b)
  | dom {X Y b : Term} : Switch X Y → Switch (pi X b) (pi Y b)
  | cod {X a b : Term} : Switch a b → Switch (pi X a) (pi X b)
  | ann {X Y b : Term} : Switch X Y → Switch (lam X b) (lam Y b)
  | body {X a b : Term} : Switch a b → Switch (lam X a) (lam X b)

theorem Switch.red (h : Switch m n) : Red m n := by
  induction h with
  | atGen => exact enable
  | left _ ih => exact .app ih .refl
  | right _ ih => exact .app .refl ih
  | dom _ ih => exact .pi ih .refl
  | cod _ ih => exact .pi .refl ih
  | ann _ ih => exact .lam ih .refl
  | body _ ih => exact .lam .refl ih

theorem Switch.plain (h : Switch m n) (p : Plain n) : Plain m := by
  intro Y e
  subst m
  cases h with
  | ann => exact p _ rfl
  | body r => cases r

inductive Changes : Term → Term → Prop
  | done {m : Term} : Changes m m
  | more {m n q : Term} : Switch m n → Changes n q → Changes m q

theorem Changes.red (h : Changes m n) : Red m n := by
  induction h with
  | done => exact .refl
  | more a _ ih => exact a.red.trans ih

theorem Changes.plain (h : Changes m n) (p : Plain n) : Plain m := by
  induction h with
  | done => exact p
  | more a _ ih => exact a.plain (ih p)

private theorem both (F : Term → Term → Term)
    (left : ∀ {m n a}, Switch m n → Switch (F m a) (F n a))
    (right : ∀ {m a b}, Switch a b → Switch (F m a) (F m b))
    (x : Changes m n) (y : Changes a b) : Changes (F m a) (F n b) := by
  induction x with
  | done =>
    induction y with
    | done => exact .done
    | more t _ ih => exact .more (right t) ih
  | more t _ ih => exact .more (left t) ih

private theorem assign (h : D P Γ gen T) : D P Γ waitGen T := by
  have functional : Functional P :=
    ⟨fun {_ _ _} _ _ => rfl, fun {_ _ _ _} _ _ => rfl⟩
  have g := TypeEquation.inContext (Subject.sound genTyped) (valid h) (by intro; rfl)
  have w := TypeEquation.inContext (Subject.sound waitTyped) (valid h) (by intro; rfl)
  exact .conv rfl w (sortOf h) (Uniqueness.unique functional g h)

/-- The fully delayed term has the very same ordinary assignment. -/
theorem delayAll (q : Prepared n) (d : D P Γ n T) :
    ∃ m, SilentArgs m ∧ D P Γ m T ∧ Changes m n := by
  induction q generalizing Γ T with
  | source => exact ⟨_,waiting,assign d,.more .atGen .done⟩
  | @var i => exact ⟨var i,trivial,d,.done⟩
  | sort => exact ⟨s,trivial,d,.done⟩
  | app _ _ p u v =>
    cases view d with
    | app t h e =>
      obtain ⟨m,a,g,w⟩ := u t
      obtain ⟨n,b,j,r⟩ := v h
      exact ⟨app m n,⟨a,b,r.plain p⟩,
        .conv rfl (.app g j) (sortOf d) ((Conv.red (Root.arg _ r.red)).trans e),
        both app Switch.left Switch.right w r⟩
  | pi _ _ u v =>
    cases view d with
    | prod t h _ e =>
      obtain ⟨m,a,g,w⟩ := u t
      obtain ⟨n,b,j,r⟩ := v h
      exact ⟨pi m n,⟨a,b⟩,.conv rfl (.prod g (underNew j g w.red) trivial) (sortOf d) e,
        both pi Switch.dom Switch.cod w r⟩
  | lam _ _ u v =>
    cases view d with
    | abs t l e =>
      obtain ⟨_,k⟩ := domain l
      obtain ⟨m,a,g,w⟩ := u k
      obtain ⟨n,b,j,r⟩ := v t
      exact ⟨lam m n,⟨a,b⟩,.conv rfl (abstractAt g (underNew j g w.red)) (sortOf d)
        ((Conv.red (.pi w.red .refl)).trans e),both lam Switch.ann Switch.body w r⟩

end FrontierResearch.BlockedCalls.Product

