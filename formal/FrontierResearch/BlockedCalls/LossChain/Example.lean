import FrontierResearch.BlockedCalls.LossChain.Function

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence

open FrontierResearch.Loop
open WrappedCalls.Checks
open WrappedCalls.Loop (C)
open Delay (P)
open WrappedCalls.Projection WrappedCalls.Descent
variable {w x y z : Term}

/-- A copy of the recursive function survives underneath an erased
    argument of the identity annotation. -/
def Y (w : Term) := pi s (app (lam result s) (w.ren Nat.succ))
def context := app (app (var 0) yes) (sample (Y (var 0)))
def test (w : Term) := app (app w yes) (sample (Y w))
def testCut (k : Nat) := trial context (fun _ => op) k
def body := pi (arr (arr base s) s) (app (var 0) (lam base callBody))

private theorem openAt (w : Term) : context.inst w = test w := by
  simp only [context,test,sample,Y,inst,sub,sub_ren_succ]
  rfl

private theorem trialAt (k : Nat) :
    testCut k = test (cut (fun _ => op) 0 k) := by
  simp only [testCut,trial,context,test,sample,Y,sub,sub_ren_succ]
  rfl

private theorem turn (w x : Term) :
    Head (app (app (app op w) yes) x) (app (app w no) x) := by
  have h : Head (app (app (app op (var 1)) yes) (var 0)) (app (app (var 1) no) (var 0)) :=
    .cons (.left (.left .root)) (.cons (.left .root) (.cons .root
      (.cons (.left .root) (.cons .root .nil))))
  exact mapHead h (fun i => if i = 0 then x else w)

private theorem stop (w x : Term) : Head (app (app (app op w) no) x) x := by
  have h : Head (app (app (app op (var 1)) no) (var 0)) (var 0) :=
    .cons (.left (.left .root)) (.cons (.left .root) (.cons .root
      (.cons (.left .root) (.cons .root (.cons .root .nil)))))
  exact mapHead h (fun i => if i = 0 then x else w)

private theorem before (h : Head w (app op x)) (k : Head x (app op y)) :
    Head (test w) (app (lam (arr base base) body) (ident (Y w))) := by
  have r : Head (sample (var 0)) (app (lam (arr base base) body) (ident (var 0))) :=
    .cons (.left .root) (.cons .root (.cons (.left .root) .nil))
  exact (((h.left _).left _).trans (turn x _)).trans
    ((((k.left _).left _).trans (stop y _)).trans (mapHead r (single (Y w))))

private theorem expose (h : Head w (app op x)) (k : Head x (app op y)) :
    Head (test w) (ex (((Y w).ren Nat.succ).ren Nat.succ)) := by
  exact (before h k).trans (.cons .root .nil)

theorem early : ¬ Ready (testCut 1) := by
  rw [trialAt]
  rintro ⟨_,_,h⟩
  have t := suffix (turn (var 0) _) h
  cases t with
  | cons g _ => cases g with | left j => cases j with | left e => cases e

private theorem openTyped : R P [result] context s := by
  have a : R P [] result s := Certify.certificate (k := 15) rfl
  exact Certify.sound (k := 26) (valid (Has.start a)) rfl

private theorem cutTyped : R P [result] (testCut 2) s := by
  have a : R P [] result s := Certify.certificate (k := 15) rfl
  exact Certify.sound (k := 30) (valid (Has.start a)) rfl


private theorem rawBook {A B : Term} (r : Book (pi A B)) (u : FreeOfId (pi A B) = true) :
    Book (ex (pi A B)) := by
  have unit : Book base := .pi .sort .sort
  have idBook : Book (ident (pi A B)) := by
    refine .lam r .var ?_ ?_
    · intro _ g
      cases g with | direct h => cases h | wrap h => cases h
    intro h; cases h
  refine .pi (.pi (.pi unit .sort) .sort)
    (.app .var (.lam unit (.app (.app idBook .var) .sort) ?_ ?_))
  · intro z h C D t
    cases h with
    | direct => cases t with | nil => exact unit | cons g _ => cases g
    | wrap e =>
      cases e with
      | here => cases t with | nil => exact r | cons g _ => cases g
      | right w => cases w
      | left w =>
        cases w with
        | right w => cases w
        | left w =>
          cases w with
          | ann w => exact (noWrap u w).elim
          | body w => cases w
  · intro _ D E k F G h
    cases k with
    | cons j _ => cases j
    | nil => cases h with | cons j _ => cases j

private theorem finite : Covered (testCut 2) := by
  let v := app op (app op (var 0))
  let z := ((Y v).ren Nat.succ).ren Nat.succ
  have a : R P [] result s := Certify.certificate (k := 15) rfl
  have b : R P [base,arr (arr base s) s,result] z s := by
    have g : R P [result] (arr (arr base s) s) s :=
      Certify.sound (k := 18) (valid (Has.start a)) rfl
    have j : R P [arr (arr base s) s,result] base s :=
      Certify.sound (k := 12) (valid (Has.start g)) rfl
    exact Certify.sound (k := 27) (valid (Has.start j)) rfl
  have u : FreeOfId z = true := rfl
  rw [trialAt]
  exact ⟨_,_,expose (w := v) .nil .nil,rawBook (freeRecord (Subject.sound b) u) u⟩

theorem twoUnfoldings :
    R P [result] (testCut 2) s ∧ Covered (testCut 2) ∧
    R P [] (test (fn 0)) s ∧ Covered (test (fn 0)) := by
  rw [← openAt]
  exact ⟨cutTyped,finite,instantiate openTyped checkFn,
    controlTower.one context 2 (checked 2).1 (Subject.sound cutTyped) finite⟩

private theorem freeSelect (u : FreeOfId w = true) (e : Select false x w) :
    Report x w ∧ FreeOfId x = true := by
  induction w with
  | var | sort => cases e
  | app _ _ v z | pi _ _ v z =>
    rcases e with h|h
    · exact (v ((Bool.and_eq_true _ _).mp u).1 h).imp_left Or.inl
    exact (z ((Bool.and_eq_true _ _).mp u).2 h).imp_left Or.inr
  | lam _ _ v z =>
    obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp u).1
    rcases e with ⟨rfl,t|⟨_,h,_⟩⟩|h|h
    · exact ⟨.inl (.direct t),l⟩
    · exact (noWrap r h).elim
    · exact (v l h).imp_left (fun q => .inr (.inl q))
    exact (z r h).imp_left (fun q => .inr (.inr q))

private theorem selectable (u : FreeOfId w = true) (k : Acc Project w) : Acc (Move false) w := by
  induction k with
  | intro w _ ih =>
    constructor
    rintro z ⟨_,_,j,t⟩
    obtain ⟨p,f⟩ := freeSelect (freeHead u j) t
    exact ih _ ⟨_,_,j,p⟩ f

private theorem jump (i : Nat) : Head (fn i) (app op (fn (i+1))) := by
  obtain ⟨_,q,p⟩ := fnNext i
  exact .cons q p

private theorem original : Head (test (fn 0)) (ex (Y (fn 0))) := by
  have p := expose (jump 0) (jump 1)
  have c : Shut (Y (fn 0)) := by
    intro σ
    simp only [Y,sub,sub_ren_succ,controlTower.closed 0 _]
    rfl
  rwa [c.renames,c.renames] at p

private theorem firstChoice :
    Move false base (test (fn 0)) ∧ Acc (Move false) (test (fn 0)) := by
  have r := twoUnfoldings.2.2.2.accessible
  have u : FreeOfId (Y (fn 0)) = true := rfl
  have k : Project (Y (fn 0)) (test (fn 0)) :=
    ⟨_,_,original,.inr (.inr (.inl (.wrap .here)))⟩
  have v := selectable u (r.inv k)
  refine ⟨⟨_,_,original,.inr (.inr (.inl ⟨rfl,.inr ⟨_,.here,by intro e; cases e⟩⟩))⟩,?_⟩
  have a : Acc (Move false) base :=
    Acc.intro _ (fun _ h => ((WrappedCalls.Loop.stops false 0).2.2 _ h).elim)
  constructor
  rintro x ⟨_,_,p,s'⟩
  rw [same p original rfl rfl] at s'
  simp only [ex,base,arr,s,ident,ren,Select,or_false,false_or] at s'
  rcases s' with h|h|h
  · exact h.1.symm ▸ a
  · rcases h.2 with t|⟨_,t,_⟩ <;> cases t
  exact v.inv ⟨_,_,.nil,h⟩

private theorem supplied : Mismatch (Y (fn 0)) (test (fn 0)) := by
  refine ⟨⟨_,_,.nil⟩,_,_,_,_,_,_,before (jump 0) (jump 1),.root,⟨_,_,.nil⟩,
    .cod (.right (.body .here)),.nil,⟨_,_,.nil⟩,?_⟩
  intro A B C D h j ρ e
  cases h with
  | cons t _ => cases t
  | nil => cases j with | nil => cases e | cons t _ => cases t

private theorem entry :
    Silent (test (fn 0)) (app (lam (arr base base) body) (ident (Y (fn 0)))) := by
  have q : Head (app (app (fn 0) yes) (var 0)) (var 0) :=
    ((((jump 0).left _).left _).trans (turn (fn 1) _)).trans
      ((((jump 1).left _).left _).trans (stop (fn 2) _))
  have v := throughFree q rfl (a := sample (Y (fn 0))) (by intro Y e; cases e)
  change Silent (app (app ((fn 0).inst _) yes) (sample (Y (fn 0)))) (sample (Y (fn 0))) at v
  rw [inst,controlTower.closed 0 _] at v
  have r : Silent (sample (Y (fn 0))) (app (lam (arr base base) body) (ident (Y (fn 0)))) := by
    exact .cons (.left .root) (by intro _ e; cases e) (.cons .root (by intro _ e; cases e)
      (.cons (.left .root) (by intro _ e; cases e) .nil))
  suffices ∀ {a b c : Term}, Silent a b → Silent b c → Silent a c from this v r
  intro a b c h e
  induction h with
  | nil => exact e
  | cons k w _ ih => exact .cons k w (ih e)

theorem unique (k : Need y (test (fn 0))) : y = Y (fn 0) := by
  obtain ⟨_,_,_,j,g,_⟩ := entry.need k
  cases j with
  | nil => cases g with | root => rfl | left t => cases t
  | cons u j =>
    cases u with
    | left t => cases t
    | root => cases j with | cons t _ => cases t | nil => cases g

/-- Active mismatch, with one genuine selection. The identity
    annotation contains the entire closed program. -/
theorem behavior :
    Mismatch (Y (fn 0)) (test (fn 0)) ∧ Active (Y (fn 0)) (test (fn 0)) ∧
    (∀ y, ¬ Loss P [] y (test (fn 0))) ∧ (∀ y, ¬ Blocked y (test (fn 0))) ∧
    Move false base (test (fn 0)) ∧ Acc (Move false) (test (fn 0)) := by
  have t : FreeOfId (Y (fn 0)) = true := rfl
  have d : D P [] (Y (fn 0)) s := by
    obtain ⟨_,_,_,_,g⟩ := Chain.sorted (Subject.sound twoUnfoldings.2.2.1)
      (skew supplied).active.need
    exact g
  have c : Covered (Y (fn 0)) := ⟨_,_,.nil,freeRecord d t⟩
  refine ⟨supplied,(skew supplied).active,?_,?_,firstChoice⟩
  · intro y g
    cases unique (active g).need
    exact (child g).2.2.2 c
  intro y g
  cases unique g.1.need
  exact g.2 c.accessible

end FrontierResearch.BlockedCalls.LossChain