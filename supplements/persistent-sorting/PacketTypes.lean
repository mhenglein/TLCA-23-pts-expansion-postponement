import PacketLoop
import PacketOpen
import FrontierResearch.PairWitness.Stages

/-! Exact R typing of the indexed inputs at every carrier.
    Work over a fresh type variable and an operator first. -/
namespace FrontierResearch.Packet.Family
open Tm Regular HeadFrame
open Loop (s U omega diag sigma plus step lemmaH arr pow)
open TwinStream (Head)
open ContextStep (sh)
open HeadCall (CanType)
open PairWitness.Stages (combine precompose)
open Delay (P)
open ExtraArgument.Fixed (NF)
variable {A B δ F c h x y a m t T : Term} {Γ : List Term} {σ : Nat → Term}

def triple (m : Term) := sh (sh (sh m))
def argument (T : Term) := lam U (arr (diag (var 0)) (sh T))
def openHandler (δ F : Term) :=
  lam U (lam (app (sigma (var 0)) (sh δ)) (lam (diag (var 1))
    (app (triple F) (start (triple δ) (var 0) (var 1)))))

def K (δ F : Term) : Nat → Term
  | 0 => openHandler δ F
  | i+1 => plus (K δ F i)

def run (T F : Term) (i : Nat) := start (argument T) (C i) (K (argument T) F i)

private theorem plusSub (m : Term) (σ : Nat → Term) : (plus m).sub σ = plus (m.sub σ) := by
  unfold plus
  rw [sub,sub,sub_ren_succ]
  rfl

private theorem cSub (i : Nat) (σ : Nat → Term) : (C i).sub σ = C i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [C,step,sub,sub,sub_ren_succ,ih]
    rfl

private theorem kSub (δ F : Term) (i : Nat) (σ : Nat → Term) :
    (K δ F i).sub σ = K (δ.sub σ) (F.sub σ) i := by
  induction i with
  | zero =>
    simp only [K,openHandler,start,triple,sh,sub,sub_ren_succ]
    rfl
  | succ i ih => rw [K,K,plusSub,ih]

theorem argumentSub (T : Term) (σ : Nat → Term) :
    (argument T).sub σ = argument (T.sub σ) := by
  simp only [argument,arr,sh,sub,sub_ren_succ]
  rfl

theorem runSub (T F : Term) (i : Nat) (σ : Nat → Term) :
    (run T F i).sub σ = run (T.sub σ) (F.sub σ) i := by
  change (app (app (app (C i) (argument T)) (K (argument T) F i)) (C (i+1))).sub σ = _
  rw [sub,sub,sub,cSub,cSub,kSub,argumentSub]
  rfl

private theorem tripleInst (m x y c : Term) :
    (((triple m).sub (lift (lift (single x)))).sub (lift (single y))).inst c = m := by
  unfold triple sh
  rw [sub_ren_succ,sub_ren_succ,← inst,inst_ren_succ,
    sub_ren_succ,← inst,inst_ren_succ,inst_ren_succ]

private theorem kHead (δ F : Term) (i : Nat) (x y c : Term) :
    Head (app (app (app (K δ F i) x) y) c) (app F (start δ c y)) := by
  induction i generalizing x with
  | zero =>
    refine .cons (.left (.left .root)) (.cons (.left .root) (.cons .root ?_))
    have e (m : Term) :
        (((triple m).sub (lift (lift (single x)))).sub (lift (single y))).sub (single c) = m :=
      tripleInst _ _ _ _
    change Head ((((app (triple F) (start (triple δ) (var 0) (var 1))).sub
      (lift (lift (single x)))).sub (lift (single y))).inst c) _
    simp only [inst,start,sub,e]
    change Head (app F (start δ c ((y.ren Nat.succ).inst c))) _
    rw [inst_ren_succ]
    exact .nil
  | succ i ih =>
    refine .cons (.left (.left .root)) ?_
    change Head (app (app (app (((K δ F i).ren Nat.succ).inst x) _) y) c) _
    rw [inst_ren_succ]
    exact ih _

theorem runStream (T F : Term) : Stream F (run T F) := by
  intro i
  obtain ⟨_,l,k⟩ := (left i (argument T) (K (argument T) F i)).left (step (C i))
  exact ⟨_,l,k.trans (kHead _ _ i _ _ _)⟩

def X : Term := var 1
def Y : Term := var 0
def env := [arr (var 0) (var 0),s]

private theorem empty : Valid P .only [] := ⟨fun h => .ax h, fun h => by cases h⟩

theorem environment : Valid P .only env := by
  have u : R P [] s s := .ax trivial
  have v : R P [s] (var 0) s := .start u
  exact (empty.extend u).extend (.prod (u := ()) v (.wk v v) trivial)

theorem initial : R P env (run X Y 0) X :=
  Certify.sound (k := 39) environment rfl

private theorem operator : R P env Y (arr X X) := environment.vars .zero

private theorem carrier : R P env X s := environment.vars (.succ .zero)

theorem plain (i : Nat) : D P env (run X Y i) X := by
  induction i with
  | zero => exact Subject.sound initial
  | succ i ih =>
    have u := Subject.reduction ih ((runStream X Y i).head.red)
    cases Uniqueness.view u with
    | app g b _ =>
      have e := (Uniqueness.piParts
        (Uniqueness.unique Reflection.oneSort.1 g (Subject.sound operator))).1
      exact .conv rfl b (Subject.sound carrier) e

private theorem split {f a : Term} (k : CanType P env (app f a)) :
    CanType P env f ∧ CanType P env a := by
  obtain ⟨_,v⟩ := k
  obtain ⟨_,_,j,h,_⟩ := Pair.appInv v
  exact ⟨⟨_,j⟩,⟨_,h⟩⟩

private theorem arguments :
    R P (pow U :: env) (plus (var 0)) (sh (pow U)) ∧
      R P (U :: env) (Loop.shift (var 0)) (sh U) := by
  have z : R P env U s := Certify.sound (k := 28) environment rfl
  have w : R P env (pow U) s := Certify.sound (k := 28) environment rfl
  exact ⟨Certify.sound (k := 28) (environment.extend w) rfl,
    Certify.sound (k := 28) (environment.extend z) rfl⟩

theorem pieces (i : Nat) :
    CanType P env (C i) ∧ CanType P env (K (argument X) Y i) := by
  induction i with
  | zero =>
    have u : CanType P env (run X Y 0) := ⟨_,initial⟩
    exact ⟨(split (split (split u).1).1).1,(split (split u).1).2⟩
  | succ i h =>
    cases i with
    | zero => exact ⟨precompose h.1 arguments.1,precompose h.2 arguments.2⟩
    | succ i => exact ⟨precompose h.1 arguments.1,precompose h.2 arguments.2⟩

theorem generic (i : Nat) : R P env (run X Y i) X := by
  have d := plain i
  have u : CanType P env (run X Y 0) := ⟨_,initial⟩
  have q := (split (split (split u).1).1).2
  have y : CanType P env (run X Y i) := by
    apply combine d _ (pieces (i+1)).1
    cases Uniqueness.view d with
    | app f _ _ =>
      apply combine f _ (pieces i).2
      cases Uniqueness.view f with
      | app g _ _ => exact combine g (pieces i).1 q
  obtain ⟨_,l⟩ := y
  exact .reduce rfl l (NF.var.down
    (Uniqueness.unique Reflection.oneSort.1 (Subject.sound l) d))

private def put (T F : Term) : Nat → Term
  | 0 => F
  | _+1 => T

/-- No normal form is needed for either the carrier or the operator.
    They can involve variables of the same ambient context. -/
theorem typed (v : R P Γ T s) (d : R P Γ F (arr T T)) (i : Nat) :
    R P Γ (run T F i) T := by
  have h : MapTo P .only env Γ (put T F) := by
    refine ⟨valid v,?_⟩
    intro j A l
    cases l with
    | zero => exact d
    | succ k =>
      cases k with
      | zero => exact v
      | succ a => cases a
  have t := transport (generic i) h
  rw [runSub] at t
  exact t

private theorem fixedShift (v : Independent x) : sh x = x := by
  rw [sh,ren_as_sub,v _]

private theorem fixedTriple (v : Independent x) : triple x = x := by
  rw [triple,fixedShift v,fixedShift v,fixedShift v]

theorem stageEq (v : Independent T) (d : Independent F) (i : Nat) :
    run T F i = stage (argument T) F i := by
  have u : Independent (argument T) := by
    intro σ
    rw [argumentSub,v _]
  have e : K (argument T) F i = H (argument T) F i := by
    induction i with
    | zero =>
      rw [K,H,openHandler,fixedShift u,fixedTriple u,fixedTriple d]
      rfl
    | succ i ih => rw [K,H,ih]
  rw [run,e]
  rfl

theorem exactStages (v : R P [] T s) (d : R P [] F (arr T T)) (i : Nat) :
    R P [] (stage (argument T) F i) T := by
  rw [← stageEq (NormalTelescope.closed v) (NormalTelescope.closed d)]
  exact typed v d i

theorem failure (v : R P [] T s) (d : R P [] F (arr T T))
    (l : R P [T] m s) (o : Nat)
    (k : Head (m.inst (run T F o)) (PairWitness.box () x))
    (h : ¬ HeadCall.Recover P [] x) :
    ∃ n, ∀ i, n ≤ i → R P [T] (m.sub (cut F i)) s ∧
      OpenLoss P [T] (m.sub (cut F i)) := by
  have a : R P [] (m.inst (run T F o)) s := instantiate l (typed v d o)
  have c := NormalTelescope.closed d
  obtain ⟨n,u⟩ := reflectLoss c ((runStream T F).suffixes o) (Subject.sound l)
    ⟨⟨_,_,k⟩,fun b => h (readBox a k b)⟩
  refine ⟨n,fun i z => ⟨?_,u i z ⟨_,.refl,typed v d (o+i)⟩⟩⟩
  have b : R P [T] (iter F i) T := by
    clear z
    induction i with
    | zero =>
      have y := Has.start v
      rw [NormalTelescope.closedRen v] at y
      exact y
    | succ i ih =>
      have p := Has.app (NormalTelescope.anywhere d (valid ih)) ih
      rwa [inst_ren_succ] at p
  have g : MapTo P .only [T] [T] (cut F i) := by
    refine ⟨valid l,?_⟩
    intro j L y
    cases y with
    | zero =>
      rw [sub_ren,NormalTelescope.closed v]
      exact b
    | succ k => cases k
  exact transport l g

end FrontierResearch.Packet.Family
