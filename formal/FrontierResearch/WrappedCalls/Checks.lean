import FrontierResearch.WrappedCalls.Descent
import FrontierResearch.DemandTest
import FrontierResearch.DescentTest

namespace FrontierResearch.WrappedCalls.Checks
open Tm Projection Regular TwinStream HeadFrame Supply Occurrence FrontierResearch.WrappedCalls.Descent
open Loop (Term s arr)
open Delay (P)
open FrontierResearch.Stream (Closed)
variable {X Y W Z B : Term}

/-- The C040 counterexample has no ordinary typing for the compound
    substitution despite the separate R proofs. -/
theorem untyped :
    R P [DemandTest.dom,s] DemandTest.f (arr (var 1) s) ∧
    R P [s] DemandTest.idX (arr (var 0) (var 0)) ∧
    DemandTest.f.inst DemandTest.idX = DemandTest.wrapped ∧
    ¬ D P [s] DemandTest.idX DemandTest.dom ∧
    ∀ T, ¬ D P [s] DemandTest.wrapped T :=
  ⟨DemandTest.source.1, DemandTest.source.2.1, DemandTest.source.2.2.1,
    (DemandTest.boundary.2.2.2 s).1,fun T => (DemandTest.boundary.2.2.2 T).2⟩

/-- The inner annotation contracts to the outer product. -/
def base := pi s s
def longer := app (ident s) base
def ex (Y : Term) :=
  pi (arr (arr base s) s)
    (app (var 0) (lam base (app (app (ident Y) (var 0)) s)))

theorem convertible :
    R P [] (ex longer) s ∧ Red longer base ∧ longer ≠ base ∧
    Next false base (ex longer) ∧ ¬ Call true base (app (app (ident longer) (var 0)) s) := by
  refine ⟨Certify.certificate (k := 15) rfl, .beta, (by intro e; cases e),
    ⟨clearPi _ _ _,_,_,.nil,.inr (.inr (.inl ⟨rfl,.inr ⟨_,.here,by intro h; cases h⟩⟩))⟩,?_⟩
  rintro (u | ⟨Y,w,h⟩)
  · simp [Demand.Uses, ident, longer, base, s] at u
  · cases w with
    | here =>
      obtain ⟨_,_,e⟩ := h rfl
      cases e with
      | cons j _ => cases j
    | right v => cases v
    | left v =>
      cases v with
      | right q => cases q
      | left q =>
        cases q with
        | body f => cases f
        | ann f =>
          cases f with
          | left z => cases z with
            | ann k => cases k
            | body k => cases k
          | right z => cases z with
            | dom k => cases k
            | cod k => cases k

def reverseEx :=
  pi (arr (arr longer s) s)
    (app (var 0) (lam longer (app (app (ident base) (var 0)) s)))

/-- Conversely, this wrapper's annotation occurs strictly later in
    the head computation of X. The recursive supply test applies. -/
theorem shorter :
    R P [] reverseEx s ∧ Next true longer reverseEx ∧ base ≠ longer.ren Nat.succ := by
  refine ⟨Certify.certificate (k := 15) rfl,
    ⟨clearPi _ _ _,_,_,.nil,.inr (.inr (.inl ⟨rfl,.inr ⟨_,.here,?_⟩⟩))⟩,by intro e; cases e⟩
  intro _
  exact ⟨Nat.succ,⟨Nat.pred,fun _ => rfl⟩,.cons .root .nil⟩

private theorem first (x : Closed W) (y : Closed B) :
    Head (Stream.next W B) (pi s (Stream.out W B)) := by
  refine .cons .root ?_
  rw [Stream.contractPi x y]
  exact .nil

private theorem activeNext (x : Closed W) (y : Closed B) (r : Ready W) :
    Active W (Stream.next W B) := by
  have j : May 0 (pi s ((Stream.test W B).ren Nat.succ)) := by
    exact ⟨_,.refl,.cod (.cod (.right (.body .here)))⟩
  refine ⟨r,_,_,.nil,.root j,s,Stream.out W B,?_⟩
  rw [Stream.contractPi x y]
  exact .nil

private theorem accNext (x : Closed W) (y : Closed B) (g : Acc Need W) :
    Acc Need (Stream.next W B) := by
  constructor
  rintro z ⟨_,_,_,h,u,_⟩
  cases h with
  | nil =>
    cases u with
    | root => exact g
    | left q => cases q
  | cons j p =>
    cases j with
    | left w => cases w
    | root =>
      rw [Stream.contractPi x y] at p
      cases p with
      | nil => cases u
      | cons w _ => cases w

def finite (n : Nat) := (DescentTest.family n).W

theorem down (n : Nat) :
    R P [] (finite n) s ∧ Ready (finite n) ∧ Acc Need (finite n) := by
  refine ⟨(DescentTest.family n).w,?_⟩
  induction n with
  | zero =>
    refine ⟨⟨_,_,.nil⟩,?_⟩
    constructor
    rintro _ ⟨_,_,_,p,g,_⟩
    cases p with
    | nil => cases g
    | cons z _ => cases z
  | succ n ih =>
    let l := DescentTest.family n
    exact ⟨⟨_,_,first l.x l.y⟩,accNext l.x l.y ih.2⟩

/-- No uniform finite cap. Every prescribed number of both kinds
    of steps occurs, descending the C020 family toward its base. -/
theorem finiteSteps (n : Nat) :
    Next true (finite n) (finite (n+1)) ∧ Active (finite n) (finite (n+1)) := by
  let l := DescentTest.family n
  have q : Move true l.W (Stream.next l.W l.B) := by
    refine ⟨_,_,first l.x l.y,.inr (.inr (.inr (.inl ⟨rfl,.inr ⟨_,.here,?_⟩⟩)))⟩
    intro _
    exact ⟨Nat.succ,⟨Nat.pred,fun _ => rfl⟩,by rw [l.x.renames]; exact .nil⟩
  exact ⟨⟨Projection.ofNeed (down (n+1)).2.2,q⟩,activeNext l.x l.y (down n).2.1⟩

/-- Q036 implies the stronger dependency and, separately, refutes
    historical EP for the one-sort specification via C020. -/
theorem consequence (w : Nat → Term) (c : ∀ i, Closed (w i))
    (d : R P [] (w 0) s)
    (h : ∀ i, ∃ Z, Head (w i) (frame () s Z (w (i+1)) (w (i+1)))) :
    (∀ n, ∃ j, n ≤ j ∧ ¬ Acc Blocked (w j)) ∧ ¬ EP P := by
  constructor
  · apply equalCase w (Subject.sound d)
    intro i
    obtain ⟨_,r⟩ := h i
    exact ⟨_,_,r,.inr (.inr (.inr (.inl ⟨rfl,.inr ⟨_,.here,
      fun _ => ⟨Nat.succ,⟨Nat.pred,fun _ => rfl⟩,by rw [(c _).renames]; exact .nil⟩⟩⟩)))⟩
  · obtain ⟨_,p⟩ := h 0
    refine DescentTest.refute c ?_ d p.red
    intro i A B q
    obtain ⟨Z,k⟩ := h i
    obtain ⟨_,_,e,_,r⟩ := (k.factor q).pi_inv
    cases e
    exact ⟨Z,_,_,.refl,.refl,r⟩
end FrontierResearch.WrappedCalls.Checks
