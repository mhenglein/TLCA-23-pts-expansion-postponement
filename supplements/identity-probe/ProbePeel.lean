import ProbeSteps

namespace FrontierResearch.IdentityProbe
open Tm Regular Root Spines Alternating IdentityEdge
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H body)
open ContextStep (sh)
open PredicateUse (count uses)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {Γ Δ : List (Tm S)}
  {X Y A B T U f d k i m n a b c g h : Tm S}

open UpperCall (tag)

theorem tagStep (p : Red (tag e T) m) : ∃ X, Red T X ∧ m = tag e X := by
  obtain ⟨_, _, rfl, k, z⟩ := p.pi_inv
  cases z.fromSort
  exact ⟨_, k, rfl⟩

theorem peelType (r : Rules P e) (p : Red (app (identity e) (tag e T)) m) :
    ∃ X, Red T X ∧
      (m = app (identity e) (tag e X) ∨ m = lam (tag e X) (var 0)) := by
  obtain ⟨_, _, g, q, k⟩ := fromApp p
  cases (ClosedReturn.fixed r).2.1.frozen g
  obtain ⟨_, h, rfl⟩ := tagStep q
  rcases k with rfl | ⟨_, _, eq, j⟩
  · exact ⟨_, h, .inl rfl⟩
  · cases eq
    obtain ⟨_, _, rfl, y, z⟩ := fromLam (A := tag e _) (b := var 0) j
    cases NF.var.frozen z
    obtain ⟨_, t, rfl⟩ := tagStep y
    exact ⟨_, h.trans t, .inr rfl⟩

theorem peelFunction (r : Rules P e) (p : Red (app (app (identity e) (tag e T)) f) m) :
    (∃ X g, Red T X ∧ Red f g ∧
      (m = app (app (identity e) (tag e X)) g ∨ m = app (lam (tag e X) (var 0)) g)) ∨
    Red f m := by
  obtain ⟨_, _, l, u, j⟩ := fromApp p
  obtain ⟨_, q, w⟩ := peelType r l
  rcases j with rfl | ⟨_, _, rfl, k⟩
  · exact .inl ⟨_, _, q, u, w.imp (fun z => by rw [z]) (fun z => by rw [z])⟩
  · rcases w with eq | eq
    · cases eq
    cases eq
    exact .inr (u.trans k)

theorem peelActual (r : Rules P e) (p : Red (one e T f d) m) :
    Early e T f d m ∨ Red (app f d) m := by
  obtain ⟨_, _, l, z, j⟩ := fromApp p
  rcases peelFunction r l with ⟨_, _, i, q, w⟩ | h
  · rcases j with rfl | ⟨_, _, rfl, k⟩
    · rcases w with rfl | rfl
      · exact .inl ⟨_, _, _, i, q, z, .first⟩
      · exact .inl ⟨_, _, _, i, q, z, .second⟩
    · rcases w with eq | eq <;> cases eq
  · right
    rcases j with rfl | ⟨_, _, rfl, k⟩
    · exact .app h z
    · exact .trans (.app h z) (.trans .beta k)

theorem toCall (r : Rules P e) (p : Red (app (bridge e T f d) (identity e)) m) :
    Early e T f d m ∨ Red (app f d) m := by
  obtain ⟨_, _, l, z, j⟩ := fromApp p
  cases (ClosedReturn.fixed r).2.1.frozen z
  obtain ⟨_, _, _, i, q, h, rfl⟩ := parts r l
  rcases j with rfl | ⟨_, _, w, k⟩
  · exact .inl ⟨_, _, _, i, q, h, .entry⟩
  · cases w
    rw [ClosedReturn.expose] at k
    rcases peelActual r k with ⟨_, _, _, a, b, c, v⟩ | y
    · exact .inl ⟨_, _, _, i.trans a, q.trans b, h.trans c, v⟩
    · exact .inr (.trans (.app q h) y)

end FrontierResearch.IdentityProbe
