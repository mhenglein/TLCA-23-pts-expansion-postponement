import FrontierResearch.UpperCallSpine

namespace FrontierResearch.UpperCall
open Tm Regular
open ContextStep (sh)
open Spines (Test Spine feed changeH)
open FirstGap (Upper)
open Root (Handles)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q s : S} {A B X Y T U W K : Tm S}
  {a b c d f g h m n x y : Tm S} {args : List (Tm S)} {σ : Nat → Tm S} {ρ : Nat → Nat}
  {i j k : Nat}

def body (i : Nat) (args : List (Tm S)) := app (var (i+1)) (feed (var 0) (args.map sh))
def tester (i : Nat) (T : Tm S) (args : List (Tm S)) := lam T (body i args)

theorem testerRen (i : Nat) (T : Tm S) (args : List (Tm S)) (ρ : Nat → Nat) :
    (tester i T args).ren ρ = tester (ρ i) (T.ren ρ) (args.map (·.ren ρ)) := by
  simp only [tester, body, sh, ren, ren_ren, WrapTransfer.feedRen, List.map_map, Function.comp_def]
  rfl

theorem feedSub (m : Tm S) (xs : List (Tm S)) (σ : Nat → Tm S) :
    (feed m xs).sub σ = feed (m.sub σ) (xs.map (·.sub σ)) := by
  induction xs generalizing m with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem bodyInst (i : Nat) (args : List (Tm S)) (f : Tm S) :
    (body i args).inst f = app (var i) (feed f args) := by
  change app (var i) ((feed (var 0) (args.map sh)).inst f) = _
  rw [inst, feedSub]
  have q (x : Tm S) : (x.ren Nat.succ).sub (single f) = x := inst_ren_succ _ _
  simp only [sh, List.map_map, Function.comp_def, q]
  rw [show List.map (fun x => x) args = args from List.map_id args]
  rfl

theorem applied (k : R P Γ (var i) (pi W (sort e)))
    (p : Spine P (Upper P) Γ T args U) (c : Conv U W)
    (h : Test P (Upper P) Γ g T) :
    Handles P Γ (app (var i) (feed g args)) (sort e) :=
  (Spines.neutralStep (varStuck _) (varHandles k) (changeH (h p) c)).2

theorem bodyHandles (k : R P Γ (var i) (pi W (sort e)))
    (p : Spine P (Upper P) Γ T args U) (c : Conv U W)
    (x : R P Γ X (sort s)) (j : Red T X) :
    Handles P (X :: Γ) (body i args) (sort e) := by
  have b := weaken x
  intro n d
  exact applied (b.only k) ((moveList b p).change (Conv.red (j.ren _)).symm)
    (Spines.convRen c _) ((variableSafe (.start x)).here b.valid) d

theorem sortTest {K : Spines.Class S} (g : Handles P Γ m (sort s)) : Test P K Γ m (sort s) := by
  intro args U path
  cases path with
  | nil c => exact changeH g c
  | cons c =>
    obtain ⟨_, p, q⟩ := c.join
    obtain ⟨_, _, rfl, _⟩ := q.pi_inv
    cases p.fromSort

theorem components (c : Conv (pi A B) (pi X Y)) : Conv A X ∧ Conv B Y := by
  obtain ⟨_, p, q⟩ := c.join
  obtain ⟨_, _, rfl, a, b⟩ := p.pi_inv
  obtain ⟨_, _, e, x, y⟩ := q.pi_inv
  cases e
  exact ⟨.trans (.red a) (.symm (.red x)), .trans (.red b) (.symm (.red y))⟩

end FrontierResearch.UpperCall
