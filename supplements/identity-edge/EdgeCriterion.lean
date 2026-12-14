import EdgeFundamental

namespace FrontierResearch.IdentityEdge
open Tm Regular Root Spines Alternating Pivotal
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M : Pool S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {X Y A B T U f d k i m : Tm S} {xs : List (Tm S)}
open ContextStep (sh)
open NormalTelescope (Plus enrich)
variable {σ : Nat → Tm S} {b : Tm S} {o : S}

theorem original (v : Valid P .only Γ) : Args P Γ Γ var := by
  refine ⟨v, ?_⟩
  intro j A l
  rw [sub_id]
  have d : ∃ s, R P Γ A (sort s) := by
    induction l with
    | zero =>
      obtain ⟨_, x⟩ := ProductHead.previous (v.vars .zero)
      exact ⟨_, .wk x x⟩
    | succ _ ih =>
      obtain ⟨_, x⟩ := ProductHead.previous (v.vars .zero)
      obtain ⟨_, y⟩ := ih (valid x)
      exact ⟨_, .wk y x⟩
  obtain ⟨_, x⟩ := d
  exact varLower (v.vars l) (Subject.sound x)

theorem sufficient (h : Promotion P) : EP P := by
  apply (Functions.criterion P).mpr
  intro Γ L b B X c s U hb _ hd r
  have g := instantiate hb hd
  have x := fundamental h (enrich (Subject.sound g))
  have q : Test P (Lower P) Γ ((b.inst (lam X c)).sub var) ((B.inst (lam X c)).sub var) :=
    x (original (valid hd))
  rw [sub_id, sub_id] at q
  exact q.empty r

theorem promotion (P : Spec S) : EP P ↔ Promotion P :=
  ⟨fun ep _ _ _ _ u => Alternating.collapse ep u, sufficient⟩

theorem criterion (r : Rules P e) : EP P ↔ Accepts P e := by
  constructor
  · intro ep
    exact acceptsOfNoSelf r (fun _ x => refute x ep)
  · intro ok
    exact sufficient (fun _ _ _ g x => promote r ok g x)

theorem graph (r : Rules P e) : EP P ↔ ∀ Γ, ¬ Edge P (point Γ e) (point Γ e) :=
  ⟨fun ep _ p => refute p ep, fun h => (criterion r).mpr (acceptsOfNoSelf r h)⟩

theorem gap (r : Rules P e) : EP P ↔ ∀ Γ, Valid P .only Γ → low P (point Γ e) := by
  constructor
  · exact fun ep _ v => Alternating.collapse ep (upperI r v)
  intro h
  apply (graph r).mpr
  intro Γ p
  have x := (endpoints p).1
  obtain ⟨_, _, _, _, _, _, _, _, w, _⟩ := witness p
  exact x.2 (h Γ w.valid)

theorem failure (r : Rules P e) : (¬ EP P) ↔ ∃ Γ k, Bad P Γ e k := by
  constructor
  · intro n
    apply Classical.byContradiction
    intro none
    apply n
    apply (criterion r).mpr
    intro Γ k v u
    exact Classical.byContradiction (p := Handles P Γ (app k (identity e)) (sort e))
      fun t => none ⟨Γ, k, v, u, t⟩
  · rintro ⟨_, _, h⟩
    exact refute (self r h)

end FrontierResearch.IdentityEdge
