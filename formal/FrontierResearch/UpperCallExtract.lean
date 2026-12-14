import FrontierResearch.UpperCallSlot

namespace FrontierResearch.UpperCall
open Tm Regular
open NormalTelescope (Rules)
open Spines (Safe Spine feed expandH changeH feedRed)
open FirstGap (Upper Lower)
open Root (Handles)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q s t : S} {A B L X Y U W E : Tm S}
  {a b c d f g h m r w x y z : Tm S} {args : List (Tm S)} {j k l : Nat}

def Problem (P : Spec S) :=
  ∃ Γ s A B X b Y c args W t,
    Slot P Γ s A B (lam X b) (lam Y c) args W ∧ R P Γ W (sort t)

theorem extract (r : Rules P e) (v : Valid P .only Γ)
    (h : Upper P Γ f (pi A B)) (k : Safe P (Lower P) Γ (pi A B) (sort s))
    (j : Upper P Γ a A) (p : Spine P (Lower P) Γ (B.inst a) args U)
    (bad : ¬ Handles P Γ (feed (app f a) args) U) : Problem P := by
  have clash : FirstGap.Clash P Γ f a A B := ⟨v, h, j, fun z => bad (z p)⟩
  obtain ⟨g, l⟩ := Pivotal.endpoints (FirstGap.edge clash)
  obtain ⟨_, _, rf⟩ := GapTerm.expose g
  obtain ⟨Y, m, ra⟩ := GapTerm.expose l
  obtain ⟨_, _, d, w, x⟩ := (h.2.2.here v).empty rf
  obtain ⟨X, b, rfl, _, _⟩ := Root.fromLam d
  obtain ⟨_, _, y, z, u⟩ := (k.here v).empty w
  rw [z.fromSort] at u
  obtain ⟨L, E, rfl, al, be⟩ := (w.trans y).pi_inv
  obtain ⟨_, du⟩ := h.2.1
  obtain ⟨_, db⟩ := codomain du
  obtain ⟨_, _, q, t, path⟩ := canonical p (instantiate db j.1)
  obtain ⟨W, c, aW⟩ := (expanded r v t).sorted
  have uw := q.trans (Conv.red c).symm
  obtain ⟨_, dl⟩ := domain u
  have j' := FirstGap.change (GapTerm.down ra j) (Subject.sound dl) (Conv.red al)
  refine ⟨Γ, s, L, E, X, b, Y, m, args, W, _, ?_, aW⟩
  refine ⟨u, safeDown k (w.trans y),
    FirstGap.change (GapTerm.down (rf.trans d) h) (Subject.sound u) (Conv.red (w.trans y)),
    .reduce rfl x y, j', ?_, ?_⟩
  · exact (endChange path (Conv.red c).symm).change
      (Conv.red ((be.sub (single _)).trans (Root.arg E ra))).symm
  intro out
  exact bad (expandH (changeH out uw.symm) (feedRed (.app (rf.trans d) ra) args))

theorem problem (r : Rules P e) (ne : ¬ EP P) : Problem P := by
  apply Classical.byContradiction
  intro no
  apply ne
  apply frontEP
  intro Γ f a A B s v h k j args U p
  apply Classical.byContradiction
  intro bad
  exact no (extract r v h k j p bad)

end FrontierResearch.UpperCall
