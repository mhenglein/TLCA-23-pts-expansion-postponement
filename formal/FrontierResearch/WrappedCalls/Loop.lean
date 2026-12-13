import FrontierResearch.WrappedCalls.Checks

namespace FrontierResearch.WrappedCalls.Loop
open Tm Projection Regular TwinStream Supply HeadFrame Checks FrontierResearch.Loop
open FrontierResearch.WrappedCalls.Descent
open Delay (P)

/-- A typed supply sequence. The redex that takes the identity
    returns a fixed product with a different, perfectly real call. -/
def fixed := ex base
def discard (x : Term) := lam (arr x x) fixed
def run (x : Term) := app (discard x) (ident x)
def op := lam s (run (var 0))
def handler (f : Term) :=
  lam U (lam (app (sigma (var 0)) delta)
    (lam (diag (var 1)) (app f (call (var 0) (var 1)))))

def C : Nat → Term
  | 0 => lemmaH
  | i+1 => step (C i)

def H : Nat → Term
  | 0 => handler op
  | i+1 => plus (H i)

def atIndex (i : Nat) := call (C i) (H i)

private theorem template : R P [arr s s] (call lemmaH (handler (var 3))) s := by
  have a : R P [] s s := .ax trivial
  have p : R P [] (arr s s) s := .prod a (.wk a a) trivial
  apply Certify.sound (k := 31) (valid (Has.start p))
  rfl

theorem seedTyped : R P [] (atIndex 0) s := by
  have p : R P [] op (arr s s) := by
    apply Certify.sound (k := 18) ⟨fun h => .ax h, fun h => by cases h⟩
    rfl
  exact instantiate template p

private theorem left (i : Nat) (p h : Term) :
    Head (app (app (C i) p) h) (app (app h omega) (plus h)) := by
  induction i generalizing p with
  | zero => exact .cons (.left .root) (.cons .root .nil)
  | succ i ih =>
    refine .cons (.left .root) ?_
    change Head (app (app (((C i).ren Nat.succ).inst p) _) h) _
    rw [inst_ren_succ]
    exact ih _

private theorem right (i : Nat) (x y c : Term) :
    Head (app (app (app (H i) x) y) c) (app op (call c y)) := by
  induction i generalizing x with
  | zero =>
    refine .cons (.left (.left .root)) (.cons (.left .root) (.cons .root ?_))
    change Head (app op (app (app (app c delta) ((y.ren Nat.succ).inst c)) (step c))) _
    rw [inst_ren_succ]; exact .nil
  | succ i ih =>
    refine .cons (.left (.left .root)) ?_
    change Head (app (app (app (((H i).ren Nat.succ).inst x) _) y) c) _
    rw [inst_ren_succ]
    exact ih _

theorem supply (i : Nat) : Head (atIndex i) (run (atIndex (i+1))) := by
  refine ((left i delta (H i)).left (step (C i))).trans ?_
  refine (right i omega (plus (H i)) (step (C i))).trans ?_
  refine .cons .root ?_
  change Head ((run (var 0)).inst _) _
  simp only [run,discard,arr,inst,sub,sub_ren_succ]
  exact .nil

theorem result (i : Nat) : Head (atIndex i) fixed :=
  (supply i).trans (.cons .root .nil)

theorem endless (i : Nat) : Need (atIndex (i+1)) (atIndex i) :=
  ⟨⟨_,_,result (i+1)⟩,_,_,supply i,.root,_,_,.nil⟩

theorem notAccessibleForNeed : ¬ Acc Need (atIndex 0) := by
  intro g
  suffices ∀ x, Acc Need x → ∀ i, atIndex i ≠ x from this _ g 0 rfl
  intro x h
  induction h with
  | intro x _ ih =>
    rintro i rfl
    exact ih _ (endless i) (i+1) rfl

/-- Every actual next annotation, even in the wider move, is base.
    A second move is impossible. -/
theorem stops (eq : Bool) (i : Nat) :
    Move eq base (atIndex i) ∧ (∀ x, Move eq x (atIndex i) → x = base) ∧
    (∀ x, ¬ Move eq x base) := by
  refine ⟨⟨_,_,result i,.inr (.inr (.inl ⟨rfl,.inr ⟨_,.here,fun _ =>
    ⟨id,⟨id,fun _ => rfl⟩,.nil⟩⟩⟩))⟩,?_,?_⟩
  · rintro x ⟨_,_,h,k⟩
    rw [HeadFrame.same h (result i) rfl rfl] at k
    simp only [fixed,ex,base,arr,s,ident,ren,Select,or_false,false_or] at k
    rcases k with h|h <;> exact h.1
  · rintro x ⟨_,_,h,k⟩
    rw [HeadFrame.same h (Head.nil (m := base)) rfl rfl] at k
    exact Or.elim k id id

theorem ignored (i : Nat) : ¬ Consume (run (atIndex (i+1))) (ident (atIndex (i+1))) fixed := by
  intro c
  have k : ¬ May 0 fixed := by
    rintro ⟨t,r,w⟩
    have h : ∀ {u : Term} {n : Nat}, Twice n u → Demand.Uses n u := by
      intro u n j
      induction j with
      | here => exact Or.inr (Or.inl (Or.inl rfl))
      | left _ ih => exact Or.inr (Or.inl ih)
      | right _ ih => exact Or.inr (Or.inr ih)
      | dom _ ih | ann _ ih => exact Or.inl ih
      | cod _ ih | body _ ih => exact Or.inr ih
    have e : fixed.ren Nat.succ = fixed := rfl
    have a : R P [] fixed s := Certify.certificate (k := 16) rfl
    have y : D P [s] t s := by
      have p := Has.wk (Subject.sound a) (Has.ax (s := ()) (t := ()) trivial)
      rw [e] at p
      exact Subject.reduction p r
    obtain ⟨_,_,z⟩ := DirectDemand.required y .zero (h w)
    cases z with
    | cons j _ => cases j
  generalize e : fixed = t at c
  cases c with
  | root y => exact k y
  | left f => cases f

private theorem baseOnly {x : Term} (h : Report x fixed) : x = base := by
  simp only [fixed,ex,base,arr,s,ident,ren,Report,or_false,false_or] at h
  rcases h with k|k
  · cases k with
    | direct => rfl
    | wrap w =>
      cases w with
      | here => rfl
      | right v => cases v
      | left v =>
        cases v with
        | right v => cases v
        | left v =>
          cases v with
          | body f => cases f
          | ann f =>
            cases f with
            | dom z => cases z
            | cod z => cases z
  · cases k with
    | direct => rfl
    | wrap v => cases v

theorem rejected (i : Nat) :
    Acc Project (atIndex i) ∧
    ¬ Blocked (atIndex (i+1)) (atIndex i) := by
  have a : ∀ n, Acc Project (atIndex n) := by
    intro n
    constructor
    rintro x ⟨_,_,p,r⟩
    rw [HeadFrame.same p (result n) rfl rfl] at r
    rw [baseOnly r]
    constructor
    rintro y ⟨_,_,j,q⟩
    rw [HeadFrame.same j (Head.nil (m := base)) rfl rfl] at q
    exact (Or.elim q id id : False).elim
  exact ⟨a i,fun h => h.2 (a _)⟩

end FrontierResearch.WrappedCalls.Loop
