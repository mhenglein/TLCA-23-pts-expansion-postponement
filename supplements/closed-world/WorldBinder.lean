import WorldTests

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

theorem stuck (v : World P Γ) (k : Stuck m) (h : Handles P Γ m T) :
    Check P (high P) Γ m T := by
  intro args U path u
  induction path generalizing m with
  | nil c => exact changeH h c
  | cons c _ _ z _ i =>
    obtain ⟨l, r⟩ := neutralStep k (changeH h c) ((z.safe.here v).empty (.inl z.good))
    exact i l r u

theorem varResponse (v : World P Γ) (l : Lookup Γ j X) (c : Conv X T) :
    Handles P Γ (var j) T :=
  changeH (stableNF .var (v.valid.vars l)) c

theorem varLower (l : Lookup Γ j X) (c : Conv X T)
    (d : D P Γ (var j) T) (a : D P Γ T (sort s)) (g : Good P Γ T) :
    Lower P Γ (var j) T := by
  refine close P ⟨d, ⟨s, a⟩, g, ?_⟩
  intro Δ ρ w
  obtain ⟨_, y, q⟩ := w.vars l
  exact stuck w.world (UpperCall.varStuck (ρ j))
    (varResponse w.world y ((Conv.red q).symm.trans (convRen c ρ)))

theorem fresh (v : World P Γ) (a : D P Γ A (sort s)) (g : Good P Γ A)
    (q : Red A X) (x : R P Γ X (sort t)) :
    Map P Γ (X :: Γ) Nat.succ ∧ Lower P (X :: Γ) (var 0) (A.ren Nat.succ) := by
  have w := weaken ((g.change (.red q)).extend v x)
  have c := (Conv.red (q.ren Nat.succ)).symm
  have d := w.ordinary a
  exact ⟨w, varLower .zero c (.conv rfl (.start (Subject.sound x)) d c) d (g.move w)⟩

theorem bindHandles (r : Rules P e) (v : World P Γ)
    (a : D P Γ A (sort s)) (g : Good P Γ A)
    (z : ∀ ⦃Δ ρ m⦄, Map P Γ Δ ρ → Lower P Δ m (A.ren ρ) →
      Handles P Δ ((b.ren (under ρ)).inst m) (sort e)) :
    Handles P Γ (lam A b) (pi A (sort e)) := by
  intro V step
  obtain ⟨_, _, rfl, d, j⟩ := fromLam step
  obtain ⟨X, p, y, x⟩ := g.here v d
  obtain ⟨w, h⟩ := fresh v a g (d.trans y) x
  have f : Handles P (X :: Γ) b (sort e) := by
    intro Y u
    exact z w h (by rw [ContextStep.cancel]; exact u)
  obtain ⟨_, _, t, u, k⟩ := f j
  cases u.fromSort
  exact ⟨_, _, .lam y t, .pi (d.trans y) .refl,
    .abs k (.prod x (.wk (v.valid.sorts r.ax) x) (r.rule _))⟩

theorem bindUpper (r : Rules P e) (a : D P Γ A (sort s))
    (y : D P (A :: Γ) b (sort e)) (g : Good P Γ A)
    (z : ∀ ⦃Δ ρ m⦄, Map P Γ Δ ρ → Lower P Δ m (A.ren ρ) →
      Handles P Δ ((b.ren (under ρ)).inst m) (sort e)) :
    Upper P Γ (lam A b) (pi A (sort e)) := by
  have x : D P Γ (pi A (sort e)) (sort e) := .prod a ((valid y).sorts r.ax) (r.rule _)
  refine ⟨.abs y x, ⟨_, x⟩, g.arrow r, ?_⟩
  intro Δ ρ w xs U path endU
  change Spine P _ Δ (pi (A.ren ρ) (sort e)) xs U at path
  change Handles P Δ (feed (lam (A.ren ρ) (b.ren (under ρ))) xs) U
  cases path with
  | nil c =>
    intro Z d
    refine changeH (bindHandles r w.world (w.ordinary a) (g.move w) ?_) c d
    intro Ξ τ m h l
    rw [ren_ren] at l
    rw [ren_ren]
    have eq : (fun i => under τ (under ρ i)) = under (fun i => τ (ρ i)) := by funext i; cases i <;> rfl
    rw [eq]
    intro V p
    exact z (w.thenMap h) l p
  | @cons _ m X Y _ rest _ c _ _ use afterList =>
    obtain ⟨j, q⟩ := Uniqueness.piParts c
    have t : Conv (sort e) (Y.inst m) := convSub q (Tm.single m)
    have l := convertLow use (w.ordinary a) j.symm
    intro V p
    exact expandH (atSort (z w l) (afterList.change t) endU)
      (feedRed (Red.beta (A := A.ren ρ)) rest) p


end FrontierResearch.ClosedWorld
