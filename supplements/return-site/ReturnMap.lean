import ReturnIdentity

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

def mark (e : S) := (slot e).over (input e)
def argument (e : S) := lam (readAt e (var 1) (var 0)) (sort e)

theorem first (r : Rules P e) : R P (input e) (lhs e) (sort e) := by
  obtain ⟨l, x⟩ := inputTyping r
  exact guardSort r l (idAt r l .refl x)

theorem second (r : Rules P e) : R P (input e) (rhs e) (sort e) := by
  obtain ⟨l, x⟩ := inputTyping r
  exact guardSort r l x

theorem actual (r : Rules P e) : R P (input e) (argument e) (rhs e) := by
  obtain ⟨l, x⟩ := inputTyping r
  exact .abs (((valid x).extend (readSort r l x)).sorts r.ax) (second r)

private theorem atSort (h : R P Γ m T) (j : m = sort e) : ∃ s, T = sort s := by
  induction h with
  | ax => exact ⟨_, rfl⟩
  | @wk _ m _ _ _ _ _ i _ =>
    have g : m = sort e := by cases m <;> cases j; rfl
    obtain ⟨_, rfl⟩ := i g
    exact ⟨_, rfl⟩
  | reduce _ _ l i =>
    obtain ⟨_, rfl⟩ := i j
    exact ⟨_, l.fromSort⟩
  | conv bad => cases bad
  | _ => cases j

theorem principal (h : R P (input e) (argument e) T) (c : Conv (lhs e) T) :
    Red (rhs e) T := by
  obtain ⟨_, _, l, x, _⟩ := Repair.generation h
  obtain ⟨_, rfl⟩ := atSort x rfl
  cases Uniqueness.sortEq (Uniqueness.piParts (c.trans (.symm (.red l)))).2
  exact l

theorem ordinary (r : Rules P e) : D P (input e) (argument e) (lhs e) :=
  .conv rfl (Subject.sound (actual r)) (Subject.sound (first r))
    (.symm (.red (place e).event.one.red))

def images (e : S) : Nat → Tm S
  | 0 => sort e
  | 1 => lam (dummy e (lhs e)) (sort e)
  | 2 => argument e
  | _ => lhs e

theorem substitution (r : Rules P e) :
    MapTo P .ordinary (mark e).ctx (input e) (images e) := by
  have f := first r
  have y := (valid f).sorts r.ax
  have l := dummySort r f
  have w := ((valid l).extend l).sorts r.ax
  have k := Has.abs w (.prod l w (r.rule _))
  refine ⟨valid (Subject.sound f), ?_⟩
  intro i T a
  cases a with
  | zero => exact Subject.sound y
  | succ b =>
    cases b with
    | zero => exact Subject.sound k
    | succ c =>
      cases c with
      | zero => exact ordinary r
      | succ d =>
        cases d with
        | zero => exact Subject.sound f
        | succ l => cases l

theorem returns (r : Rules P e) :
    From P (mark e) (input e) (lhs e) (var 0) (argument e) :=
  ⟨_, substitution r, .refl, .refl, .refl⟩

theorem instanceCall (r : Rules P e) :
    R P (input e) (useId (lhs e) (argument e)) (lhs e) :=
  idAt r (first r) (place e).event.one.red (actual r)

theorem unanswered (k : Block P (input e) (lhs e) (rhs e)) :
    ¬ Answer P (input e) (argument e) (lhs e) := by
  rintro ⟨_, w, x⟩
  exact (w.expand (principal x w.conv)).win k

theorem repeatFailure (r : Rules P e) (k : Block P (input e) (lhs e) (rhs e)) :
    Failure P (mark e) := by
  have f := first r
  have y := Has.prod f (.wk f f) (r.rule _)
  have d : (sh (lhs e)).inst (argument e) = lhs e := inst_ren_succ _ _
  have t : Red ((sh (lhs e)).inst (argument e)) (lhs e) := d ▸ Red.refl
  have no := unanswered k
  refine ⟨_, _, _, _, _, _, _, _, returns r, y, .start f, actual r,
    (place e).event.one.red, t, instanceCall r, no, ?_, no, k⟩
  rw [d]
  exact no

theorem repeatSwitch (r : Rules P e) (k : Block P (input e) (lhs e) (rhs e)) :
    Switch P (input e) (lhs e) (rhs e) (argument e) (slot e) := by
  have h := Subject.sound (first r)
  have a := ordinary r
  exact ⟨_, _, _, .refl, place e, .refl, h, a, unanswered k, ⟨_, .same, actual r⟩, k,
    DomainDescent.miss k .refl ((place e).mark h) h a, repeatFailure r k⟩

theorem repeatEdge (r : Rules P e) (k : Block P (input e) (lhs e) (rhs e)) :
    Edge P (mark e) (mark e) :=
  ⟨_, _, _, _, _, _, returns r, ⟨_, first r⟩, actual r,
    (place e).event.one.red, unanswered k, repeatSwitch r k, rfl⟩

end FrontierResearch.ReturnSite
