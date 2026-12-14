import FrontierResearch.PendingDomainRepair

namespace FrontierResearch.PendingDomain
open Tm Regular
open NormalTelescope (Rules Tel closedRen anywhere)
open ExtraArgument.Fixed (NF)
open InteriorSupply (ann)
open RigidPrefix (Rigid)
open Erasing (One)
universe u
variable {S : Type u} {P : Spec S} {e p q s t : S} {A B X Y G D₀ : Tm S}
  {u v a b d f g h m n r w x y z : Tm S} {i j k : Nat} {Q : Nat → Tm S → Prop}

open RigidPrefix (Flat)
open ClosedReturn (H identity)
open NormalReturn (arr)

theorem inactive (h : NF m) (d : Find Q k m) : False := by
  induction d with
  | root => exact ActualIdentity.noStep h .beta
  | fn _ i => cases h with | app x _ _ => exact i x
  | arg _ i => cases h with | app _ x _ => exact i x
  | ann _ i => cases h with | lam x _ => exact i x
  | body _ i => cases h with | lam _ x => exact i x
  | dom _ i => cases h with | pi x _ => exact i x
  | cod _ i => cases h with | pi _ x => exact i x

theorem singleCall (f : NF (lam A b)) (g : NF a) (h : NF (b.inst a))
    (t : uses 0 b ≤ 1) : Safe (app (lam A b) a) := by
  have shape : ∀ {X}, Red (app (lam A b) a) X → X = app (lam A b) a ∨ NF X := by
    intro X r
    apply Erasing.iterate (G := fun x => x = app (lam A b) a ∨ NF x) _ r (.inl rfl)
    rintro _ _ u (rfl | v)
    · cases u with
      | beta => exact .inr h
      | funPos s => exact (ActualIdentity.noStep f s).elim
      | arg s => exact (ActualIdentity.noStep g s).elim
    · exact (ActualIdentity.noStep v u).elim
  constructor
  · intro X r d
    rcases shape r with rfl | v
    · cases d with
      | root w => exact w (Rigid.zero _)
      | fn w => exact inactive f w
      | arg w => exact inactive g w
    · exact inactive v d
  · intro X Y H r s w
    rcases shape r with rfl | v
    · cases s with
      | root => exact (Nat.not_succ_le_self 1 (Nat.le_trans w t)).elim
      | fn u => exact (ActualIdentity.noStep f u.event.one).elim
      | arg u => exact (ActualIdentity.noStep g u.event.one).elim
    · exact (ActualIdentity.noStep v s.event.one).elim

def relay (e : S) : Tm S :=
  app (lam (H e) (app (var 1) (var 0))) (identity e)

theorem control (r : Rules P e) :
    R P [arr (H e) (sort e)] (relay e) (sort e) ∧ Safe (relay e) ∧
    ¬ Flat 0 (relay e) ∧ One (relay e) (ThreeInputs.atIdentity e) := by
  obtain ⟨m, n, h, v⟩ := ClosedReturn.fixed r
  have t := SingleChange.arrow r h (.ax r.ax)
  have z := anywhere h (Tel.nil.valid.extend t)
  have y := Has.wk (Has.start t) z
  rw [closedRen t, closedRen t] at y
  have w := Has.start z
  rw [closedRen h] at w
  have p : R P [H e, arr (H e) (sort e)] (app (var 1) (var 0)) (sort e) :=
    .app (B := sort e) y w
  have b : R P [arr (H e) (sort e)] (pi (H e) (sort e)) (sort e) :=
    .prod z ((valid p).sorts r.ax) (r.rule _)
  refine ⟨.app (B := sort e) (.abs p b) (anywhere v (valid z)), ?_, ?_,
    One.beta (b := app (var 1) (var 0))⟩
  · exact singleCall (.lam m (.app .var .var (by intro _ _ d; cases d))) n
      (ThreeInputs.inputNF e) (by simp [uses])
  · intro g
    cases g with
    | app _ q =>
      cases q with
      | lam _ _ q =>
        cases q with
        | lam w _ _ =>
          obtain ⟨D₀, j⟩ := w
          cases D₀ <;> simp [ren] at j
          omega

/-- A raw loop. No typing is asserted. -/
def half (e : S) := lam (sort e) (app (var 0) (var 0))

theorem loop (e : S) :
    let m := app (half e) (half e)
    Safe m ∧ One m m ∧ ¬ ∃ n, Red m n ∧ NF n := by
  let m := app (half e) (half e)
  have x : NF (half e) := .lam .sort (.app .var .var (by intro _ _ d; cases d))
  have u : One m m := One.beta (b := app (var 0) (var 0))
  have shape : ∀ {n}, Red m n → n = m := by
    intro n g
    apply Erasing.iterate (G := fun y => y = m) _ g rfl
    rintro _ _ w rfl
    dsimp only [m, half] at w
    cases w with
    | beta => rfl
    | funPos z | arg z => exact (ActualIdentity.noStep x z).elim
  refine ⟨⟨?_, ?_⟩, u, ?_⟩
  · intro X r d
    rw [shape r] at d
    dsimp only [m, half] at d
    cases d with
    | root w => exact w (Rigid.zero _)
    | fn w | arg w => exact inactive x w
  · intro X Y H r s _
    rw [shape r] at s
    dsimp only [m, half] at s
    cases s with
    | root => exact .lam (Rigid.zero _) .sort (.app .var .var)
    | fn w | arg w => exact (ActualIdentity.noStep x w.event.one).elim
  · rintro ⟨_, g, n⟩
    rw [shape g] at n
    exact ActualIdentity.noStep n u

end FrontierResearch.PendingDomain
