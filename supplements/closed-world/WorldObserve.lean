import WorldPath

namespace FrontierResearch.ClosedWorld
open Tm Regular Root
open Spines (Spine feed convRen renId changeH expandH feedRed Stuck neutralStep)
open Alternating (Node Pool Incl usePool)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open UpperCall (Moves)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M J : Pool S}
  {Γ Δ Ξ Z : List (Tm S)} {ρ τ : Nat → Nat} {j : Nat}
  {X Y A B T U f d k i m n b : Tm S} {xs : List (Tm S)}

open ContextStep (sh)

def watch (j : Nat) (A : Tm S) (xs : List (Tm S)) :=
  lam A (app (var (j+1)) (feed (var 0) (shift Nat.succ xs)))

theorem argument (m : Tm S) (xs : List (Tm S)) (ρ : Nat → Nat) (a : Tm S) :
    ((feed m (shift Nat.succ xs)).ren (under ρ)).inst a =
      feed ((m.ren (under ρ)).inst a) (shift ρ xs) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    have h : ((sh x).ren (under ρ)).inst a = x.ren ρ := by
      unfold sh
      rw [ren_ren, ← inst_ren_succ (x.ren ρ) a, ren_ren]
      rfl
    change ((feed (app m (sh x)) (shift Nat.succ xs)).ren (under ρ)).inst a = _
    rw [ih]
    change feed (app _ (((sh x).ren (under ρ)).inst a)) _ = _
    rw [h]
    rfl

theorem see (j : Nat) (A m : Tm S) (xs : List (Tm S)) :
    Red (app (watch j A xs) m) (app (var j) (feed m xs)) := by
  have h := argument (var 0) xs id m
  have e : under id = id := by funext i; cases i <;> rfl
  have q : shift id xs = xs := by simp [shift, renId]
  rw [e, renId, renId, q] at h
  refine .trans .beta ?_
  change Red (app (var j) ((feed (var 0) (shift Nat.succ xs)).inst m)) _
  rw [h]
  exact .refl

theorem watchUpper (r : Rules P e) (v : World P Γ) (a : D P Γ A (sort s))
    (g : Good P Γ A) (p : Path P Γ A xs T) (l : Lookup Γ j (pi X (sort e)))
    (h : Red T X) (u : Good P Γ T) :
    Upper P Γ (watch j A xs) (pi A (sort e)) := by
  refine bindUpper r a ?_ g ?_
  · have w : Moves P Γ (A :: Γ) Nat.succ := fun _ _ d => .wk d a
    obtain ⟨_, y⟩ := p.sorted
    have z : D P Γ (var j) (pi T (sort e)) :=
      .conv rfl (Subject.sound (v.valid.vars l)) (arrowUpper r v y u).typed
        (.symm (.red (.pi h .refl)))
    exact .app (B := sort e) (.wk z a) (p.typed w (.start a))
  · intro Δ ρ m w i
    change Handles P Δ (app (var (ρ j)) (((feed (var 0) (shift Nat.succ xs)).ren
      (under ρ)).inst m)) (sort e)
    rw [argument]
    obtain ⟨_, q, t⟩ := w.vars l
    have y : Handles P Δ (feed m (shift ρ xs)) (T.ren ρ) := by
      intro W d
      exact (openLow P i).safe.here w.world (p.future w) (.inl (u.move w)) d
    have z : Handles P Δ (var (ρ j)) (pi (T.ren ρ) (sort e)) :=
      varResponse w.world q (.symm (.red (.trans (.pi (h.ren ρ) .refl) t)))
    intro W d
    exact (neutralStep (UpperCall.varStuck _) z y).2 d

/-- Recover the argument's type from the actual declaration, even if
    the observation is returned at an unrelated assignment. -/
theorem read {n : Tm S} (q : R P Γ (app (var j) n) U)
    (l : Lookup Γ j (pi X (sort e))) : ∃ B, Red X B ∧ R P Γ n B := by
  obtain ⟨_, _, f, a, _⟩ := Pair.appInv q
  obtain ⟨_, _, w, t, _⟩ := (Pair.varInv f l).pi_inv
  cases w
  exact ⟨_, t, a⟩


end FrontierResearch.ClosedWorld
