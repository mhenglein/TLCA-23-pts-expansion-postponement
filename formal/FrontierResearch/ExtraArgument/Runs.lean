import FrontierResearch.ExtraArgument.Mixed
import FrontierResearch.FiniteTable

/-!
Repeat a block with n consecutive r visits followed by one e visit,
using the same single declaration as in the finite example.
-/
namespace FrontierResearch.ExtraArgument.Mixed
open Tm Regular S

def block (j n : Nat) (X : T) := wrap j (layer j E X) n
def endo := pi E E
def build (n : Nat) := lam E (block 1 n (var 0))
def stepFn (n : Nat) := lam endo (lam E
  (app (((build n).ren Nat.succ).ren Nat.succ) (app (var 1) E)))

private theorem substitute (n : Nat) (X : T) :
    (block 1 n (var 0)).inst X = block 0 n X := by
  have commute (Z : T) :
      (Z.ren Nat.succ).ren (under Nat.succ) = (Z.ren Nat.succ).ren Nat.succ := by
    rw [ren_ren, ren_ren]
    rfl
  have aux (L : S) (Y : T) :
      (layer 1 (sort L) Y).inst X = layer 0 (sort L) (Y.inst X) := by
    simp only [inst, layer, arg, pack, sub, commute, sub_ren_succ, lift, single, ren, under]
    rfl
  induction n with
  | zero => exact aux e (var 0)
  | succ n ih =>
    change (layer 1 Rr (block 1 n (var 0))).inst X = layer 0 Rr (block 0 n X)
    unfold Rr
    rw [aux, ih]

theorem stepTyped (n : Nat) : R table ctx (stepFn n) (pi endo endo) := by
  have k : R table ctx (var 0) decl := .start declared
  have a : R table ctx E E := (valid k).sorts Ax.ee
  have z : R table ctx endo E := .prod a (.wk a a) Rule.ee
  have j : R table (E :: ctx) (var 1) decl := .wk k a
  have h : R table ctx (build n) endo :=
    .abs (wrapTyped j (active j (.start a)) n).1 z
  have x : R table (endo :: ctx) E E := .wk a z
  have f : R table (E :: endo :: ctx) (app (var 1) E) E :=
    .app (B := E) (.wk (.start z) x) (.wk x x)
  exact .abs (.abs (.app (B := E) (.wk (.wk h z) x) f) (.wk z z)) (.prod z (.wk z z) Rule.ee)

def into (_ : Unit) := e
def run (n : Nat) (m : Loop.Term) := (Guard.changeSort into m).sub (fun _ => stepFn n)
def stage (n i : Nat) := app (run n (stream (var 0) i)) E

theorem typed (n i : Nat) : R table ctx (stage n i) E := by
  have h := FiniteTable.translate (Q := table) into (fun _ => Ax.ee)
    (fun _ => Rule.ee) (openStage i)
  have w : MapTo table .only [pi endo endo] ctx (fun _ => stepFn n) := by
    refine ⟨valid (stepTyped n), ?_⟩
    intro i A l
    cases l with
    | zero => exact stepTyped n
    | succ u => cases u
  have b : R table ctx (run n (stream (var 0) i)) endo := transport h w
  exact .app (B := E) b ((valid b).sorts Ax.ee)

theorem expose (n i : Nat) : Red (stage n i) (block 0 n (stage n (i+1))) := by
  have r := (Guard.reduces into (unfoldStream (var 0) i).red).sub (fun _ => stepFn n)
  apply Red.trans (Red.app r .refl)
  change Red (app (app (stepFn n) (run n (stream (var 0) (i+1)))) E) _
  refine Red.trans (.app .beta .refl) (.trans .beta ?_)
  let f := run n (stream (var 0) (i+1))
  change Red (app ((((build n).ren Nat.succ).ren Nat.succ |>.sub (lift (single f))).inst E)
    (app ((f.ren Nat.succ).inst E) E)) _
  rw [sub_ren_succ, inst_ren_succ, inst_ren_succ]
  change Red (app (((build n).ren Nat.succ).inst f) (stage n (i+1))) _
  rw [inst_ren_succ]
  refine Red.trans .beta ?_
  rw [substitute]
  exact .refl

/-- The first visit may include all contractions needed to expose the
    block. The other visits can have empty reductions. -/
inductive Run (X : T) : Nat → T → Prop where
  | last {m : T} : Visit 1 (arg E X) E X m → Run X 0 m
  | more {m Y : T} {n : Nat} : Visit 1 (arg Rr Y) Rr Y m → Run X n Y → Run X (n+1) m

theorem visitsInBlock {m X : T} {n : Nat} (r : Red m (block 0 n X)) : Run X n m := by
  induction n generalizing m with
  | zero => exact .last r
  | succ n ih => exact .more (Y := block 0 n X) r (ih .refl)

theorem repeatable (n : Nat) : R table ctx (stage n 0) E ∧
    ∀ i, Run (stage n (i+1)) n (stage n i) :=
  ⟨typed n 0, fun i => visitsInBlock (expose n i)⟩

theorem layersTyped (n i k : Nat) : Both ctx (block 0 k (stage n i)) :=
  wrapTyped (.start declared) (active (.start declared) (typed n i)) k

end FrontierResearch.ExtraArgument.Mixed
