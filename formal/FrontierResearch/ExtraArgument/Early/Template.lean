import FrontierResearch.ExtraArgument.Literal.Chain

/-! Check codomain templates under weak substitutions in ★:★. A slot
    outside the local telescope may have any R assignment. Only the
    heads used for inferring a lambda's result need an exact local type. -/
namespace FrontierResearch.ExtraArgument.Early
open Tm Regular Uniqueness
open PairWitness (up)
open PairWitness.Stages (combine)
open HeadCall (CanType)
open Delay (P)
open Literal (Env Means table)
abbrev Raw := Tm Unit
abbrev Code := Tm Nat
abbrev star := Loop.s

variable {Γ Δ : List Raw} {m n f A B X Y : Raw}

theorem atSort (d : D P Γ m star) (c : CanType P Γ m) : R P Γ m star := by
  obtain ⟨_, h⟩ := c
  obtain ⟨_, t⟩ := ProductHead.someSort h d
  exact t

theorem sortedOf (d : R P Γ m A) : D P Γ A star := by
  rcases regular (Subject.sound d) with ⟨_, rfl⟩ | ⟨_, w⟩
  · exact (valid (Subject.sound d)).sorts trivial
  · exact w

theorem exactApp (d : D P Γ (app f m) X) (a : R P Γ f (pi A B))
    (c : CanType P Γ m) : R P Γ (app f m) (B.inst m) := by
  obtain ⟨_, b⟩ := c
  cases view d with
  | app x y _ =>
    have l := (piParts (unique Reflection.oneSort.1 (Subject.sound a) x)).1
    obtain ⟨_, u, v⟩ := (l.trans (unique Reflection.oneSort.1 y (Subject.sound b))).join
    exact .app (.reduce rfl a (.pi u .refl)) (.reduce rfl b v)

theorem varCan {i : Nat} (v : Valid P .only Γ) (g : D P Γ (var i) A) :
    CanType P Γ (var i) := by
  cases view g with
  | varAt l _ => exact ⟨_, v.vars l⟩

inductive Loose (Γ : List Raw) : Raw → Prop where
  | typed {t} : CanType P Γ t → Loose Γ t
  | variableAt (i) : Loose Γ (var i)
  | app {f a} : Loose Γ f → Loose Γ a → Loose Γ (Tm.app f a)

theorem Loose.can (t : Loose Γ m) (v : Valid P .only Γ) (d : D P Γ m X) : CanType P Γ m := by
  induction t generalizing X with
  | typed h => exact h
  | variableAt => exact varCan v d
  | app _ _ i j =>
    cases view d with
    | app x y _ => exact combine d (i x) (j y)

theorem Loose.shift (h : Loose Γ m) (a : R P Γ A star) : Loose (A :: Γ) (up m) := by
  induction h with
  | typed t => obtain ⟨_, q⟩ := t; exact .typed ⟨_, .wk q a⟩
  | variableAt i => exact .variableAt (i+1)
  | app _ _ i j => exact .app i j

def Supply (Γ : List Raw) (σ : Nat → Raw) := ∀ i, Loose Γ (σ i)

theorem Supply.lifted {σ : Nat → Raw} (h : Supply Γ σ) (a : R P Γ A star) :
    Supply (A :: Γ) (lift σ) := by
  rintro (_|i)
  · exact .variableAt 0
  · exact (h i).shift a

def subst (φ : Env) (σ : Nat → Raw) (t : Code) := (Literal.read φ t).sub σ

structure Slots (φ : Env) (Ψ : List Code) (Γ : List Raw) (σ : Nat → Raw) : Prop where
  valid : Valid P .only Γ
  weak : Supply Γ σ
  localVar : ∀ {i T}, Lookup Ψ i T → R P Γ (σ i) (subst φ σ T)

variable {φ : Env} {Ψ : List Code} {σ : Nat → Raw} {t : Code}

theorem Slots.more (g : Means table φ) (h : Slots φ Ψ Γ σ) (a : R P Γ (subst φ σ t) star) :
    Slots φ (t :: Ψ) (subst φ σ t :: Γ) (lift σ) := by
  refine ⟨h.valid.extend a, h.weak.lifted a, ?_⟩
  intro i C l
  cases l with
  | zero =>
    unfold subst
    rw [Literal.readRen g.closed, sub_ren_succ]
    exact .start a
  | succ v =>
    unfold subst
    rw [Literal.readRen g.closed, sub_ren_succ]
    exact .wk (h.localVar v) a

def Works (φ : Env) (Ψ : List Code) (t : Code) := ∀ {Γ σ X}, Slots φ Ψ Γ σ →
  D P Γ (subst φ σ t) X → CanType P Γ (subst φ σ t)

private def find : List Code → Nat → Option Code
  | [], _ => none
  | T :: _, 0 => some (up T)
  | _ :: ψ, i+1 => (find ψ i).map up

private theorem found {i} (p : find Ψ i = some t) : Lookup Ψ i t := by
  induction Ψ generalizing i t with
  | nil => cases i <;> cases p
  | cons x ψ ih =>
    cases i with
    | zero => cases p; exact .zero
    | succ i =>
      simp only [find, Option.map_eq_some_iff] at p
      obtain ⟨_, q, rfl⟩ := p
      exact .succ (ih q)

def cod {S : Type} (C x y : Tm S) := (C.sub (lift (single x))).inst y

private def bodyOk (recTest : List Code → Code → Bool) (ψ : List Code) (b : Code) :=
  match b with
  | lam _ _ => recTest ψ b
  | app (app (var i) x) y =>
    match find ψ i with
    | some (pi _ (pi _ C)) => recTest ψ x && recTest ψ y && recTest ψ (cod C x y)
    | _ => false
  | _ => false

/-- Accept only the forms of lambda needed in the paired templates. -/
def test : Nat → List Code → Code → Bool
  | 0, _, _ => false
  | _+1, _, var _ => true
  | _+1, _, sort i => decide (i ≤ 8)
  | k+1, ψ, app a b => test k ψ a && test k ψ b
  | k+1, ψ, pi a b => test k ψ a && test k (a :: ψ) b
  | k+1, ψ, lam a b => test k ψ a && bodyOk (test k) (a :: ψ) b

theorem closedName (g : Means table φ) (v : Valid P .only Γ) {i : Nat}
    (h : i ≤ 8) : CanType P Γ (φ i) := by
  cases i with
  | zero =>
    rw [g.star]
    exact ⟨_, v.sorts (t := ()) trivial⟩
  | succ i =>
    have l : i < table.length := Nat.lt_of_succ_le h
    obtain ⟨u, T, eq⟩ : ∃ m T, table[i]? = some (m,T) := by
      rw [List.getElem?_eq_getElem l]
      exact ⟨_, _, rfl⟩
    have d := (g.entries eq).2.2.2
    exact ⟨_, TypeEquation.inContext d v (TypeEquation.closed (sortedOf d))⟩

private theorem codSub (g : Means table φ) (C x y : Code) (σ : Nat → Raw) :
    subst φ σ (cod C x y) =
      cod (subst φ (lift (lift σ)) C) (subst φ σ x) (subst φ σ y) := by
  have aux : ((pi Literal.s C).inst x : Code) =
      pi Literal.s (C.sub (lift (single x))) := rfl
  have p := sub_inst (Literal.read φ (pi Literal.s C)) (Literal.read φ x) σ
  rw [← Literal.readInst g.closed, aux] at p
  unfold subst cod
  rw [Literal.readInst g.closed, sub_inst]
  exact congrArg (fun b => b.inst ((Literal.read φ y).sub σ)) (Tm.pi.inj p).2

private theorem pairCase (g : Means table φ) {i : Nat} {x y A B C : Code}
    (l : Lookup Ψ i (pi A (pi B C))) (hx : Works φ Ψ x) (hy : Works φ Ψ y)
    (hc : Works φ Ψ (cod C x y)) (v : Slots φ Ψ Γ σ)
    (d : D P Γ (app (app (σ i) (subst φ σ x)) (subst φ σ y)) X) :
    ∃ Y, R P Γ (app (app (σ i) (subst φ σ x)) (subst φ σ y)) Y ∧ R P Γ Y star := by
  have z : R P Γ (σ i) (pi (subst φ σ A) (pi (subst φ (lift σ) B)
      (subst φ (lift (lift σ)) C))) := v.localVar l
  have r : R P Γ (app (app (σ i) (subst φ σ x)) (subst φ σ y))
      (subst φ σ (cod C x y)) := by
    rw [codSub g]
    cases view d with
    | app w e _ =>
      cases view w with
      | app _ t _ => exact exactApp d (exactApp w z (hx v t)) (hy v e)
  exact ⟨_, r, atSort (sortedOf r) (hc v (sortedOf r))⟩

theorem checked (g : Means table φ) {k : Nat} (e : test k Ψ t = true) : Works φ Ψ t := by
  induction k generalizing Ψ t with
  | zero => cases e
  | succ k ih =>
    intro Γ σ X v d
    cases t with
    | var i =>
      exact (v.weak i).can v.valid d
    | sort i =>
      change CanType P Γ ((φ i).sub σ)
      rw [g.closed i]
      exact closedName g v.valid (of_decide_eq_true e)
    | app a b =>
      obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
      cases view (show D P Γ (app (subst φ σ a) (subst φ σ b)) X from d) with
      | app x y _ => exact combine (f := subst φ σ a) (a := subst φ σ b) d (ih p v x) (ih q v y)
    | pi a b =>
      obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
      cases view (show D P Γ (pi (subst φ σ a) (subst φ (lift σ) b)) X from d) with
      | prod x y _ _ =>
        have h := atSort x (ih p v x)
        exact ⟨star, .prod h (atSort y (ih q (v.more g h) y)) trivial⟩
    | lam a b =>
      rw [test, Bool.and_eq_true] at e
      obtain ⟨p,q⟩ := e
      unfold bodyOk at q
      cases view (show D P Γ (lam (subst φ σ a) (subst φ (lift σ) b)) X from d) with
      | abs body prod _ =>
        obtain ⟨_, sortA⟩ := domain prod
        have h := atSort sortA (ih p v sortA)
        have w := v.more g h
        suffices ∃ Y, R P (subst φ σ a :: Γ) (subst φ (lift σ) b) Y ∧
            R P (subst φ σ a :: Γ) Y star by
          obtain ⟨_, z, t⟩ := this
          exact ⟨_, .abs z (.prod (u := ()) h t trivial)⟩
        split at q
        · obtain ⟨_, z⟩ := ih q w body
          obtain ⟨_, _, _, k, r⟩ := Repair.generation z
          exact ⟨_, .abs k r, r⟩
        · split at q
          · simp only [Bool.and_eq_true] at q
            obtain ⟨⟨hx,hy⟩,hc⟩ := q
            exact pairCase g (found (by assumption)) (ih hx) (ih hy) (ih hc) w body
          · cases q
        · cases q

end FrontierResearch.ExtraArgument.Early
