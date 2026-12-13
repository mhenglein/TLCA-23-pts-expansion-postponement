import FrontierResearch.TypeEquation
import FrontierResearch.BlockedCalls.LossChain.Normal

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
open WrappedCalls.Projection WrappedCalls.Checks WrappedCalls.Descent
open FrontierResearch.Loop
open Delay (P)
variable {X T : Term} {Δ : List Term}

/-- No literal identity, but return the first argument. -/
def echo := lam s (app (lam s (var 1)) s)
def spin (i : Nat) := (program i).inst echo

private theorem echoTy : R P [] echo (arr s s) :=
  Certify.sound (k := 12) ⟨fun x => .ax x,fun h => by cases h⟩ rfl

theorem spinTy : R P [] (spin 0) s := instantiate seed.1 echoTy

private theorem spinNext (i : Nat) : Strict (spin i) (app echo (spin (i+1))) := by
  have h : Head (spin i) (app echo (spin (i+1))) := mapHead (unfolding i) (single echo)
  generalize e : spin i = z at h
  cases h with
  | nil => cases e
  | cons t p => exact ⟨_,t,p⟩

private theorem spins (i : Nat) : D P [] (spin i) s ∧ FreeOfId (spin i) = true := by
  induction i with
  | zero => exact ⟨Subject.sound spinTy,rfl⟩
  | succ i ih =>
    obtain ⟨_,t,z⟩ := spinNext i
    have q : Head (spin i) (app echo (spin (i+1))) := .cons t z
    have f := (Bool.and_eq_true _ _).mp (freeHead ih.2 q) |>.2
    cases view (Subject.reduction ih.1 q.red) with
    | app g u _ =>
      cases view g with
      | abs _ r v => exact ⟨.conv (s := ()) rfl u (.ax trivial) (piParts v).1.symm,f⟩

theorem echoTower : Tower spin (fun _ => echo) :=
  ⟨spinNext,fun i => TypeEquation.closed (spins i).1,
    fun _ _ => rfl,fun i => freeRecord (spins i).1 (spins i).2⟩

def slot (x : Term) := arr s x
def recvBody (x : Term) :=
  app (lam (arr (slot x) x) base) (lam (slot x) (app (app (var 1) (var 0)) s))
def recv (x : Term) := lam (arr (slot x) (slot x)) (recvBody (x.ren Nat.succ))
def frozen := app (recv (spin 0)) (ident (slot (var 0)))
def plugIn (x : Term) := app (recv (spin 0)) (ident (slot x))
def tryAt := trial frozen (fun _ => echo)

private theorem openR : R P [s] (app (recv (var 0)) (ident (slot (var 0)))) s := by
  have z : R P [] s s := .ax trivial
  exact Certify.sound (k := 25) (valid (Has.start z)) rfl

theorem real : R P [] (plugIn (spin 0)) s := by
  have d := instantiate openR spinTy
  simp only [recv,recvBody,slot,plugIn,arr,base,ident,s,inst,sub,sub_ren_succ,single] at d ⊢
  exact d

private theorem recvClosed : Shut (recv (spin 0)) := by
  intro σ
  simp only [recv,recvBody,slot,arr,sub,sub_ren_succ,echoTower.closed 0 _]
  rfl

theorem atProgram : frozen.inst (spin 0) = plugIn (spin 0) := by
  simp only [frozen,inst,sub,recvClosed _,ident,slot,arr,sub_ren_succ]
  rfl

private theorem atCut (k : Nat) :
    tryAt k = plugIn (cut (fun _ => echo) 0 k) := by
  simp only [tryAt,trial,frozen,sub,recvClosed _,ident,slot,arr,sub_ren_succ]
  rfl

private theorem cutVar (i k : Nat) : Red (cut (fun _ => echo) i k) (var 0) := by
  induction k generalizing i with
  | zero => exact .refl
  | succ k ih => exact .trans (.app .refl (ih (i+1))) (.trans .beta .beta)

/-- Even unrestricted ordinary conversion cannot type a single cut. -/
theorem noConversion (k : Nat) : ¬ D P Δ (tryAt k) T := by
  intro h
  rw [atCut] at h
  have c := (Provenance.receiver h).1
  have e := (piParts (piParts c).1).2
  have eq := convSub e (single s)
  change Conv (((spin 0).ren Nat.succ).inst s)
    (((cut (fun _ => echo) 0 k).ren Nat.succ).inst s) at eq
  rw [inst_ren_succ,inst_ren_succ] at eq
  obtain ⟨t,p,r⟩ := (eq.trans (.red (cutVar 0 k))).join
  have w : t = var 0 := by
    refine Red.preserve r (Q := fun x => x = var 0) ?_ rfl
    rintro _ _ rfl u
    cases u
    rfl
  subst t
  cases view (Subject.reduction (spins 0).1 p) with | varAt l _ => cases l

theorem immediate (X : Term) : Covered (plugIn X) :=
  ⟨s,s,.cons .root (.cons .root .nil), .pi .sort .sort⟩

theorem everyCut (k : Nat) : Covered (tryAt k) := by
  rw [atCut]
  exact immediate _

theorem activated (X : Term) : Active (slot X) (plugIn X) :=
  ⟨⟨_,_,.nil⟩,_,_,.nil,.root (Hit.may (.right (.body .here))),_,_,.cons .root .nil⟩


private theorem onlySlot {Y : Term} (k : Need Y (plugIn X)) : Y = slot X := by
  obtain ⟨_,_,_,j,g,_⟩ := k
  cases j with
  | nil => cases g with | root => rfl | left t => cases t
  | cons u j =>
    cases u with
    | left t => cases t
    | root =>
      cases j with
      | nil => cases g with | left t => cases t
      | cons t j =>
        cases t with
        | left t => cases t
        | root => cases j with | cons t _ => cases t | nil => cases g

theorem boundaries :
    (∀ y, ¬ Loss P [] y (plugIn (spin 0))) ∧
    (∀ y, ¬ Blocked y (plugIn (spin 0))) ∧
    (∀ y, ¬ Move false y (plugIn (spin 0))) := by
  have d : D P [] (slot (spin 0)) s := by
    obtain ⟨_,_,_,_,g⟩ := Chain.sorted (Subject.sound real) (activated _).need
    exact g
  have f : FreeOfId (slot (spin 0)) = true := by
    rw [slot,arr,(echoTower.closed 0).renames]
    exact (Bool.and_eq_true _ _).mpr ⟨rfl,(spins 0).2⟩
  have c : Covered (slot (spin 0)) := ⟨_,_,.nil,freeRecord d f⟩
  refine ⟨?_,?_,?_⟩
  · intro y g
    cases onlySlot (active g).need
    exact (child g).2.2.2 c
  · intro y g
    cases onlySlot g.1.need
    exact g.2 c.accessible
  rintro y ⟨_,_,p,j⟩
  have h : Head (plugIn (spin 0)) base := .cons .root (.cons .root .nil)
  rw [same p h rfl rfl] at j
  exact (WrappedCalls.Loop.stops false 0).2.2 y ⟨_,_,.nil,j⟩

end FrontierResearch.BlockedCalls.LossChain
