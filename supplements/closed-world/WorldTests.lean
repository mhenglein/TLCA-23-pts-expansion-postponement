import WorldSort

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

def Check (P : Spec S) (M : Pool S) (Γ : List (Tm S)) (m A : Tm S) :=
  ∀ ⦃xs U⦄, Spine P (usePool M) Γ A xs U → End P Γ U → Handles P Γ (feed m xs) U

def Safe (P : Spec S) (M : Pool S) (Γ : List (Tm S)) (m A : Tm S) :=
  ∀ ⦃Δ ρ⦄, Map P Γ Δ ρ → Check P M Δ (m.ren ρ) (A.ren ρ)

theorem Check.empty (h : Check P M Γ m A) (g : End P Γ A) : Handles P Γ m A :=
  h (.nil (.red .refl)) g

theorem Check.change (h : Check P M Γ m A) (c : Conv A T) : Check P M Γ m T :=
  fun _ _ path => h (path.change c)

theorem Safe.here (h : Safe P M Γ m A) (v : World P Γ) : Check P M Γ m A := by
  have y := h (Map.self v)
  rwa [renId, renId] at y

theorem Safe.move (h : Safe P M Γ m A) (w : Map P Γ Δ ρ) : Safe P M Δ (m.ren ρ) (A.ren ρ) := by
  intro Ξ τ z
  rw [ren_ren, ren_ren]
  exact h (w.thenMap z)

theorem Safe.change (h : Safe P M Γ m A) (c : Conv A T) : Safe P M Γ m T :=
  fun _ ρ w => (h w).change (convRen c ρ)

theorem disjoint (c : Conv (sort e) (pi A B)) : False := by
  obtain ⟨_, p, q⟩ := c.join
  obtain ⟨_, _, rfl, _⟩ := q.pi_inv
  cases p.fromSort

theorem atSort (h : Handles P Γ m (sort e)) : Check P M Γ m (sort e) := by
  intro args U path _
  cases path with
  | nil c => exact changeH h c
  | cons c => exact (disjoint c).elim

theorem stableNF (n : NF m) (a : R P Γ m T) : Handles P Γ m T := by
  intro X p
  cases n.frozen p
  exact ⟨_, _, .refl, .refl, a⟩

/-- A different operator from C033. A test may narrow declarations,
    all input assignments are good, and end assignments are restricted. -/
structure Entry (P : Spec S) (M : Pool S) (Γ : List (Tm S)) (m A : Tm S) : Prop where
  typed : D P Γ m A
  sorted : ∃ s, D P Γ A (sort s)
  good : Good P Γ A
  safe : Safe P M Γ m A

def F (P : Spec S) (M : Pool S) : Pool S := fun x => Entry P M x.ctx x.term x.type

theorem anti (P : Spec S) (h : Incl M J) : Incl (F P J) (F P M) := by
  intro x d
  refine ⟨d.typed, d.sorted, d.good, ?_⟩
  intro Δ ρ w args U path
  exact d.safe w (path.mono (fun k => h k))

def low (P : Spec S) : Pool S := fun x =>
  ∀ J : Pool S, Incl (F P (F P J)) J → J x

def high (P : Spec S) := F P (low P)
abbrev Upper (P : Spec S) := usePool (high P)
abbrev Lower (P : Spec S) := usePool (low P)

theorem close (P : Spec S) : Incl (F P (high P)) (low P) := by
  intro x h J j
  exact j (anti P (anti P (M := low P) (fun _ l => l J j)) h)

theorem openLow (P : Spec S) : Incl (low P) (F P (high P)) := by
  intro x h
  exact h _ (anti P (anti P (close P)))

theorem included (P : Spec S) : Incl (low P) (high P) := by
  intro x h
  exact h _ (anti P (openLow P))

theorem Entry.move (x : Entry P M Γ m T) (w : Map P Γ Δ ρ) :
    Entry P M Δ (m.ren ρ) (T.ren ρ) := by
  obtain ⟨_, d⟩ := x.sorted
  exact ⟨w.ordinary x.typed, ⟨_, w.ordinary d⟩, x.good.move w, x.safe.move w⟩

theorem upperMove (x : Upper P Γ m T) (w : Map P Γ Δ ρ) :
    Upper P Δ (m.ren ρ) (T.ren ρ) :=
  Entry.move x w

theorem lowerMove (x : Lower P Γ m T) (w : Map P Γ Δ ρ) :
    Lower P Δ (m.ren ρ) (T.ren ρ) :=
  close P (Entry.move (openLow P x) w)

theorem convertLow (x : Lower P Γ m T) (d : D P Γ A (sort s)) (c : Conv T A) :
    Lower P Γ m A := by
  have y := openLow P x
  exact close P ⟨.conv rfl y.typed d c, ⟨_, d⟩, y.good.change c, y.safe.change c⟩

end FrontierResearch.ClosedWorld
