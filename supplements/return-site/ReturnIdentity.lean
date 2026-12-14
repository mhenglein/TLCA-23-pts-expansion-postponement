import ReturnDemand

namespace FrontierResearch.ReturnSite
open Tm Regular
open ContextStep (sh underOne)
open HeadCall (CanType Recover)
open NormalTelescope (Rules)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q s : S}
  {A B T U V L a b c m n z : Tm S}
open NormalTelescope (wrap dummy dummySort)
open ResidualCall (Source Site From Fits Answer Block Failure)
open DomainDescent (Switch Edge)

/-- The only redex we will mark is the identity at X applied to z. -/
def useId (X z : Tm S) := app (lam X (var 0)) z

def readAt (e : S) (X m : Tm S) := store e (dummy e X) (wrap e m)

def guardAt (e : S) (X m : Tm S) := pi (readAt e X m) (sort e)

theorem readSort (r : Rules P e) (l : R P Γ L (sort e)) (x : R P Γ m L) :
    R P Γ (readAt e L m) (sort e) := by
  have y := dummySort r l
  exact storeSort r (.abs (.wk x ((valid x).sorts r.ax)) y) y

theorem guardSort (r : Rules P e) (l : R P Γ L (sort e)) (x : R P Γ m L) :
    R P Γ (guardAt e L m) (sort e) := by
  have y := readSort r l x
  exact .prod y (((valid y).extend y).sorts r.ax) (r.rule _)

theorem idAt (r : Rules P e) (l : R P Γ L (sort e)) (d : Red L U) (x : R P Γ z U) :
    R P Γ (useId L z) L := by
  have p := Has.prod l (.wk l l) (r.rule _)
  have q := Has.app (.reduce rfl (.abs (.start l) p) (.pi d .refl)) x
  rwa [inst_ren_succ] at q

theorem guardLoss (r : Rules P e) (x : R P Γ z U)
    (no : ∀ ⦃v T s⦄, Red z v → R P Γ v T → R P Γ T (sort s) → False) :
    ¬ Recover P Γ (guardAt e L z) := by
  rintro ⟨_, t, _, y⟩
  obtain ⟨_, _, rfl, a, _⟩ := t.pi_inv
  obtain ⟨_, b⟩ := domain y
  have h := readStore (valid x) ⟨_, a, _, b⟩
  obtain ⟨_, _, _, k, u, w⟩ := ContextForce.sortedBody r.ax h
  exact no k u w

theorem guardSub (e : S) (L z : Tm S) (σ : Nat → Tm S) :
    (guardAt e L z).sub σ = guardAt e (L.sub σ) (z.sub σ) := by
  unfold guardAt readAt store dummy NormalReturn.arr wrap sh
  simp only [sub, sub_ren_succ]
  rfl

def input (e : S) : List (Tm S) := [var 0, sort e]
def lhs (e : S) := guardAt e (var 1) (useId (var 1) (var 0))
def rhs (e : S) := guardAt e (var 1) (var 0)
def slot (e : S) : Source S :=
  ⟨[sort e, pi (dummy e (var 1)) (sort e)], var 3, var 0, var 2⟩

theorem place (e : S) : Site (slot e) (lhs e) (rhs e) :=
  .dom (.cod (.arg (.body .root)))

theorem inputTyping (r : Rules P e) :
    R P (input e) (var 1) (sort e) ∧ R P (input e) (var 0) (var 1) := by
  have h : R P [] (sort e) (sort e) := .ax r.ax
  exact ⟨.wk (.start h) (.start h), .start (.start h)⟩

theorem guardMap (h : D P Γ L (sort e)) (z₁ : D P Γ z L) :
    MapTo P .ordinary (input e) Γ (fun i => if i = 0 then z else L) := by
  refine ⟨valid h, ?_⟩
  intro i T l
  cases l with
  | zero => exact z₁
  | succ j =>
    cases j with
    | zero => exact h
    | succ k => cases k

theorem blockedGuard (r : Rules P e) (l : R P Γ L (sort e)) (d : Red L U)
    (x : R P Γ z U) (no : ∀ ⦃v T s⦄, Red z v → R P Γ v T → R P Γ T (sort s) → False) :
    Block P (input e) (lhs e) (rhs e) := by
  have y := Subject.sound l
  have a := guardMap y (.conv rfl (Subject.sound x) y (.symm (.red d)))
  apply Block.move a
  unfold lhs rhs
  rw [guardSub, guardSub]
  apply Block.test (guardSort r l (idAt r l d x))
  intro W t f
  exact (guardLoss (L := L) r x no ⟨_, t, _, f⟩).elim

end FrontierResearch.ReturnSite
