import Packet
import FrontierResearch.Loop

/-! The indexed looping family has enough syntactic separation.
    The observer, operator and carrier need only ordinary typings. -/
namespace FrontierResearch.Packet.Family
open Tm HeadFrame Regular
open Loop (U omega diag sigma plus step lemmaH)
open TwinStream (Head)

abbrev Term := Tm Unit

def start (δ c h : Term) := app (app (app c δ) h) (step c)

def handler (δ F : Term) :=
  lam U (lam (app (sigma (var 0)) δ) (lam (diag (var 1))
    (app F (start δ (var 0) (var 1)))))

def C : Nat → Term
  | 0 => lemmaH
  | i+1 => step (C i)

def H (δ F : Term) : Nat → Term
  | 0 => handler δ F
  | i+1 => plus (H δ F i)

def stage (δ F : Term) (i : Nat) := start δ (C i) (H δ F i)

variable {δ F c h x y a m t T : Term} {P : Spec Unit}

theorem left (i : Nat) (p h : Term) :
    Moves (app (app (C i) p) h) (app (app h omega) (plus h)) := by
  induction i generalizing p with
  | zero => exact ⟨_,.left .root,.cons .root .nil⟩
  | succ i ih =>
    refine ⟨_,.left .root,?_⟩
    change Head (app (app (((C i).ren Nat.succ).inst p) _) h) _
    rw [inst_ren_succ]
    exact (ih _).head

private theorem right (u : Independent δ) (v : Independent F) (i : Nat) (x y c : Term) :
    Head (app (app (app (H δ F i) x) y) c) (app F (start δ c y)) := by
  induction i generalizing x with
  | zero =>
    refine .cons (.left (.left .root)) (.cons (.left .root) (.cons .root ?_))
    change Head ((((app F (start δ (var 0) (var 1))).sub (lift (lift (single x)))).sub
      (lift (single y))).inst c) _
    simp only [inst,start,sub,v _,u _]
    change Head (app F (start δ c ((y.ren Nat.succ).inst c))) _
    rw [inst_ren_succ]
    exact .nil
  | succ i ih =>
    refine .cons (.left (.left .root)) ?_
    change Head (app (app (app (((H δ F i).ren Nat.succ).inst x) _) y) c) _
    rw [inst_ren_succ]
    exact ih _

theorem stream (u : Independent δ) (v : Independent F) : Stream F (stage δ F) := by
  intro i
  obtain ⟨_,l,k⟩ := (left i δ (H δ F i)).left (step (C i))
  exact ⟨_,l,k.trans (right u v i _ _ _)⟩

theorem bare (δ F : Term) : Bare (stage δ F) := by
  intro i
  refine .inr ⟨_,step (C i),rfl,?_⟩
  rw [step,mass]
  omega

def before (δ F : Term) (i : Nat) := app (app (C i) δ) (H δ F i)
def gainC := mass (step (var 0))
def gainH := mass (plus (var 0))
def gain := gainC + gainH

theorem cSteps (i : Nat) : mass (C i) = mass lemmaH + i * gainC := by
  induction i with
  | zero => simp only [C,Nat.zero_mul,Nat.add_zero]
  | succ i h =>
    rw [C,step,mass,mass,renameMass,h,Nat.succ_mul]
    have eq : gainC = mass (Loop.pow U) + (0 + mass (plus (var 0)) + 1) + 1 := rfl
    rw [← Nat.add_assoc,eq]
    omega

theorem hSteps (δ F : Term) (i : Nat) :
    mass (H δ F i) = mass (handler δ F) + i * gainH := by
  induction i with
  | zero => simp only [H,Nat.zero_mul,Nat.add_zero]
  | succ i h =>
    rw [H,plus,mass,mass,renameMass,h,Nat.succ_mul]
    have eq : gainH = mass U + (0 + mass (Loop.shift (var 0)) + 1) + 1 := rfl
    rw [eq]
    omega

theorem beforeMass (δ F : Term) (i : Nat) :
    mass (before δ F i) = mass (before δ F 0) + i * gain := by
  unfold before gain
  rw [mass,mass,cSteps,hSteps,Nat.mul_add]
  rw [mass,mass,C,H]
  omega

theorem size (δ F : Term) (i : Nat) :
    mass (stage δ F i) = mass (before δ F 0) + i * gain +
      (mass lemmaH + (i+1) * gainC) + 1 := by
  change mass (app (before δ F i) (C (i+1))) = _
  rw [mass,beforeMass,cSteps]

private theorem firstPos : 0 < gainC := by
  rw [gainC,step,mass]
  omega

private theorem pos : 0 < gain := by
  have := firstPos
  unfold gain
  omega

theorem offset (δ F : Term) (ρ : Nat → Nat) (g : ρ 0 < ρ 1) :
    Separate (fun i => suffix (stage δ F) (ρ i)) where
  diff := by
    intro j k p
    have e := congrArg mass p
    simp only [suffix,size] at e
    rcases Nat.lt_trichotomy j k with l | l | l
    · have u := Nat.mul_lt_mul_of_pos_right (show ρ 0+j < ρ 0+k by omega) pos
      have v := Nat.mul_lt_mul_of_pos_right (show ρ 0+j+1 < ρ 0+k+1 by omega) firstPos
      omega
    · exact l
    · have u := Nat.mul_lt_mul_of_pos_right (show ρ 0+k < ρ 0+j by omega) pos
      have v := Nat.mul_lt_mul_of_pos_right (show ρ 0+k+1 < ρ 0+j+1 by omega) firstPos
      omega
  part := by
    intro j
    right
    refine ⟨before δ F (ρ 0+j),C (ρ 0+j+1),before δ F (ρ 1+j),C (ρ 1+j+1),rfl,rfl,?_,?_⟩
    · rw [cSteps,cSteps]
      have := Nat.mul_lt_mul_of_pos_right (show ρ 0+j+1 < ρ 1+j+1 by omega) firstPos
      omega
    · intro k
      right
      have := Nat.mul_lt_mul_of_pos_right g pos
      simp only [suffix,size,cSteps,Nat.add_mul]
      omega

def attempts (δ F m : Term) (i : Nat) :=
  ∃ A Z Y, Head (m.inst (stage δ F i))
    (frame () A Z (up (m.inst (stage δ F (i+1)))) Y)

/-- At most one index can return the exact frame with the next
    observation. No bound on the head path is assumed. -/
theorem uniqueMatch (u : Independent δ) (w : D P [] T (sort ()))
    (d : D P [] F (pi T (T.ren Nat.succ))) (l : D P [T] m t)
    (a : Observes m) {i j : Nat} (lt : i < j)
    (p : attempts δ F m i) (q : attempts δ F m j) : False := by
  have c : Independent F := fun τ =>
    (NormalTelescope.scope d τ var (by intro i h; cases h)).trans (sub_id _)
  let ρ := fun n : Nat => if n = 0 then i else j
  have ok (n) : attempts δ F m (ρ n) := by
    unfold ρ
    split <;> assumption
  have e (i : Nat) : m.sub (suffix (stage δ F) i) =
      m.inst (stage δ F i) := by
    apply NormalTelescope.scope l
    intro j g
    have : j = 0 := by simp at g; exact g
    cases this
    rfl
  apply impossible (s := ()) w d l a (stream u c) (bare δ F) (offset δ F ρ lt)
  intro i
  rw [e,e]
  exact ok i

theorem finiteMatches (u : Independent δ) (w : D P [] T (sort ()))
    (d : D P [] F (pi T (T.ren Nat.succ))) (l : D P [T] m t)
    (a : Observes m) :
    ∃ n, ∀ i, n ≤ i → ¬ attempts δ F m i := by
  by_cases h : ∃ i, attempts δ F m i
  · obtain ⟨i,p⟩ := h
    exact ⟨i+1,fun _ k => uniqueMatch u w d l a k p⟩
  · exact ⟨0,fun i _ p => h ⟨i,p⟩⟩

end FrontierResearch.Packet.Family
