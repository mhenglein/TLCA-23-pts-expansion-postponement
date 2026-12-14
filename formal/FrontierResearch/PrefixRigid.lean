import FrontierResearch.PrefixMatch

namespace FrontierResearch.PrefixCalls
open Tm TypeChange Regular DelayedTree BareResult Probe
open PairWitness (box hide)
universe u
variable {S : Type u} {A B U : Tm S} {k : Nat} {e : S}

theorem probe (h : k ≤ 3) : Walk k (W : Tm S) V :=
  Walk.contract (A := var 3) .nil (Stable.var h) (app (var 3) (var 0)) (var 1)

theorem both (e : S) :
    Walk 0 (DelayedTree.Control.input e) (box e V) ∧ Walk 0 (W : Tm S) V := by
  refine ⟨?_,probe (by decide)⟩
  have w := Walk.contract (k := 0) (A := var 3) .nil (Stable.var (by decide))
    (box e (app (var 3) (var 0))) (var 1)
  rw [PairWitness.openBox] at w
  exact w

theorem strict :
    R Delay.P Probe.Control.Γ₄ Probe.Control.call W ∧
    (¬ ∃ U, Chain W U ∧ R Delay.P Probe.Control.Γ₄ (var 0) U) ∧
    Match Delay.P Probe.Control.Γ₄ W (var 0) ∧
    Walk 0 Probe.Control.call (var 0) :=
  ⟨Probe.Control.input.1,DelayedTree.Control.typedLimit.2.2,
    ⟨_,_,.refl,probe (by decide),Probe.Control.premises.2.2⟩,
    Walk.atRoot (probe (by decide)) neutral (var 0) (var 0)⟩

/-- A term can be fixed for these rounds without being beta-normal. -/
def Rigid (k : Nat) (A : Tm S) := ∀ {U}, Round k A U → U = A

theorem Rigid.walk (h : Rigid k A) (c : Walk k A U) : U = A := by
  induction c with
  | nil => rfl
  | cons p _ i => cases h p; exact i h

theorem Rigid.pi (g : Bare A) (h : Rigid (k+1) B) : Rigid k (Tm.pi A B) := by
  intro U p
  cases p with
  | pi x y =>
    cases g.fixed (AtLevel.reduction x)
    have s : more (fun _ => True) = (fun _ => True) := by funext i; cases i <;> rfl
    have v : lift (var : Nat → Tm S) = var := by funext i; cases i <;> rfl
    rw [s,v] at y
    cases h y
    rfl

def call (A : Tm S) := app (lam A (app (var 3) (var 0))) (var 1)
def wrapped (e : S) (A : Tm S) := hide e A (app (var 3) (var 0)) (var 1)

theorem Rigid.call (s : Rigid k A) (t : ¬ Stable (some k) A) :
    Rigid k (PrefixCalls.call A) := by
  intro U p
  cases p with
  | app f a =>
    cases f with
    | lam x y =>
      cases s x
      cases (Bare.app .var .var).fixed y.red
      cases Bare.var.fixed (AtLevel.reduction a)
      rfl
  | atApp r t =>
    rw [sub_id] at r
    obtain ⟨_,_,h,g,l⟩ := Root.fromApp r
    obtain ⟨_,_,rfl,_,b⟩ := Root.fromLam h
    cases (Bare.app .var .var).fixed b
    cases Bare.var.fixed g
    rcases l with rfl | ⟨_,_,eq,v⟩
    · cases t
    · cases eq
      cases neutral v
      cases t
  | call b =>
    cases b with
    | app _ z =>
      cases z with
      | keep k => cases k
      | atVar r t => cases Bare.var.fixed r; cases t
    | atApp r t => cases neutral r; cases t
  | useArg d h _ _ => cases s d; exact False.elim (t h)

theorem Rigid.wrapped (s : Rigid k A) (t : ¬ Stable (some k) A) (e : S) :
    Rigid k (PrefixCalls.wrapped e A) := by
  intro U p
  cases p with
  | app f a =>
    cases f with
    | lam x y =>
      cases s x
      cases (Bare.prod .sort (.app .var .var)).fixed y.red
      cases Bare.var.fixed (AtLevel.reduction a)
      rfl
  | atApp r t =>
    rw [sub_id] at r
    obtain ⟨_,_,h,g,l⟩ := Root.fromApp r
    obtain ⟨_,_,rfl,_,b⟩ := Root.fromLam h
    cases (Bare.prod .sort (.app .var .var)).fixed b
    cases Bare.var.fixed g
    rcases l with rfl | ⟨_,_,eq,v⟩
    · cases t
    · cases eq
      cases (Bare.prod .sort (.app .var .var)).fixed v
      cases t with | node _ z => cases z
  | call b =>
    cases b with
    | pi _ u =>
      cases u with
      | app _ z =>
        cases z with
        | keep k => cases k
        | atVar r t => cases Bare.var.fixed r; cases t
      | atApp r t => cases (Bare.app .var .var).fixed r; cases t
  | useArg d h _ _ => cases s d; exact False.elim (t h)

theorem bound (h : 3 < k) : Rigid k (W : Tm S) := by
  refine Rigid.call (A := var 3) (fun p => Bare.var.fixed (AtLevel.reduction p)) ?_
  intro t
  let σ := fun i => if i = 3 then (W : Tm S) else var i
  have g : Keeps k 0 σ := by
    intro i w
    exact ⟨i,Nat.zero_le _,if_neg (Nat.ne_of_gt (Nat.lt_of_lt_of_le h w))⟩
  have u := t σ g (U := V) (Red.beta (b := app (var 3) (var 0)))
  cases u

theorem threshold : Walk k (W : Tm S) V ↔ k ≤ 3 := by
  refine ⟨?_, probe⟩
  intro p
  by_cases g : k ≤ 3
  · exact g
  · cases Rigid.walk (bound (Nat.lt_of_not_ge g)) p

end FrontierResearch.PrefixCalls
