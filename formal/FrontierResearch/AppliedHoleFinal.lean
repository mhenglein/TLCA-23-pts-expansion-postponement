import FrontierResearch.AppliedHoleControl

namespace FrontierResearch.AppliedHole
open Tm Regular
open ContextStep (sh)
open HeadCall (CanType)
open Loop (Term s)
open Delay (P)
variable {Γ : List Term} {B X Y T U V g c d m n t r p q u v : Term} {τ : Nat → Term}
  {ρ : Nat → Nat} {i j k l : Nat}

variable {o : Term}

open BareResult (Bare)
open DependentDomain (endpoints Walk)

theorem noEndpoint (v : Conv (family i s) U) : ¬ endpoints P Γ U := by
  intro t
  have k : ¬ SortWitness.NoPi U :=
    fun n => SortWitness.transferPi n v.symm .refl
  cases DependentDomain.range P Γ t with
  | obj _ n => exact k n
  | typ _ g =>
    rcases g with n | ⟨_, B, r, _⟩
    · exact k n
    have j := (simple i).down (v.trans (.red r)).symm
    obtain ⟨_, _, e, _, p⟩ := j.pi_inv
    cases e
    have y := Thin.through (ρ := id) (τ := fun i => Nat.succ (Nat.pred i)) p
      (by rw [ren_ren, ren_ren]; rfl)
    cases (Tm.app.inj (Tm.app.inj y).2).1

theorem mustProduct (w : Walk (endpoints P Γ) T U)
    (c : Conv (family i s) U) (g : ∃ X Y, U = pi X Y) : ∃ X Y, T = pi X Y := by
  induction w with
  | refl => exact g
  | more w j ih =>
    have t := c.trans j.conv.symm
    obtain ⟨_, _, rfl⟩ := g
    cases j with
    | pi => exact ih t ⟨_, _, rfl⟩
    | stop e _ => exact (noEndpoint c e).elim

theorem noWalk : ¬ DependentDomain.Fit P (goalType :: ctx) (var 0) (sh request) := by
  rintro ⟨_, w, x⟩
  have t := Pair.varInv x .zero
  change Red (family 1 s) _ at t
  cases (simple 1).fixed t
  obtain ⟨_, _, k⟩ := mustProduct w (i := 1) (.red .refl) ⟨_, _, rfl⟩
  cases k

theorem invisible (i j : Nat) : ¬ VisibleArgument.Shows j (result i s) := by
  rintro ⟨_, k, v⟩
  have n : Bare (result i s) := .app .var (.app .var .sort)
  cases n.fixed k
  cases v with
  | more g => cases g

theorem noVisible : ¬ VisibleArgument.Fits P (goalType :: ctx) (var 0) (sh request) := by
  rintro ⟨_, w, x⟩
  have t := Pair.varInv x .zero
  change Red (family 1 s) _ at t
  cases (simple 1).fixed t
  generalize u : sh request = m at w
  generalize v : family 1 s = n at w
  cases w with
  | same => cases u.trans v.symm
  | family p _ =>
    cases v
    cases VisibleArgument.allGood P _ p with
    | last l => exact invisible _ _ l.visible
  | seen _ p _ _ _ => exact p.noPi _ v.symm
  | cod => cases u

theorem improved (d : R P (request :: ctx) m T) :
    ∃ V, Red T V ∧ R P (goalType :: ctx) m V :=
  literalMove (.red takes) (.red takes) goalSorted d

theorem actual (d : R P (sh request :: goalType :: ctx) m T) :
    ∃ V, Red (T.inst (var 0)) V ∧ R P (goalType :: ctx) (m.inst (var 0)) V :=
  literal (i := 1) (.red (takes.ren _)) (.red (takes.ren _)) (.start goalSorted) d

theorem strict : ¬ DelayedTree.Chain request goalType :=
  fun w => by cases noChain w

theorem needOrdinary :
    R P [] (app (lam s (var 0)) s) s ∧
    Trim (good []) s (app (lam s (var 0)) s) (app s s) ∧
    ¬ CanType P [] (app s s) := by
  have t : R P [] s s := .ax trivial
  refine ⟨.app (B := s) (.abs (.start t) (arrowSorted (valid t))) t, .app .cut .cut, ?_⟩
  rintro ⟨_, k⟩
  obtain ⟨_, _, g, _⟩ := Pair.appInv k
  exact noFun (Subject.sound g)

section
open Collapse (erase Reflects typing converts instanceEq)
universe u
variable {S : Type u} {Q : Spec S} {Ξ : List (Tm S)}
  {N m₀ D₀ H q : Tm S}

theorem reflected (h : Reflects Q) (v : Conv (erase D₀) (family i s)) (w : Conv D₀ H)
    (x : R Q Ξ q H) (d : R Q (D₀ :: Ξ) m₀ N) :
    ∃ U, Red (N.inst q) U ∧ R Q Ξ (m₀.inst q) U := by
  obtain ⟨_, y⟩ := ProductHead.previous ((valid d).vars .zero)
  have k := instantiate (Subject.sound d) (.conv rfl (Subject.sound x) (Subject.sound y) w.symm)
  obtain ⟨_, _, j⟩ := literal v (converts () w) (typing x) (typing d)
  rw [← instanceEq ()] at j
  obtain ⟨_, g, c, _⟩ := h k j
  obtain ⟨_, p, r⟩ := c.join
  exact ⟨_, r, .reduce rfl g p⟩

theorem reflectedMiss (h : Reflects Q) (n : VisibleArgument.Obstruction Q Ξ q D₀ N)
    (i : Nat) : ¬ Conv (erase D₀) (family i s) := by
  intro v
  obtain ⟨_, _, _, _, _, l, _, k, x, _, y, bad⟩ := n
  obtain ⟨_, _, z⟩ := reflected h ((converts () (.red l)).symm.trans v) (.red k) x y
  exact bad ⟨_, .refl, _, z⟩

end

end FrontierResearch.AppliedHole
