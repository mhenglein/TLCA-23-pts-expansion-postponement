import IHeadCases

namespace FrontierResearch.IdentityHead
open Tm Regular Root Uniqueness
open Spines (Spine feed renId changeH)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open ClosedWorld (K World Lower Upper)
open TwinStream (Head)
open WeakHead (Step)
universe u
variable {S : Type u} {P : Spec S} {e s : S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {σ : Nat → Tm S} {j : Nat}
  {X Y A B T U f d k i m n b a : Tm S} {xs : List (Tm S)}

def Endless (m : Tm S) :=
  ∃ f : Nat → Tm S, f 0 = m ∧ ∀ n, Step (f n) (f (n+1))

theorem infinite (h : ¬ Settles m) : Endless m := by
  have next (x : {t : Tm S // ¬ Settles t}) :
      ∃ y : {t : Tm S // ¬ Settles t}, Step x.val y.val := by
    apply Classical.byContradiction
    intro no
    apply x.property
    refine ⟨x.val, .refl, ?_⟩
    intro z k
    refine no ⟨⟨z, ?_⟩, k⟩
    rintro ⟨_, y, w⟩
    exact x.property ⟨_, k.red.trans y, w⟩
  let go := fun x => Classical.choose (next x)
  let f : Nat → {t : Tm S // ¬ Settles t} :=
    Nat.rec ⟨m, h⟩ (fun _ z => go z)
  exact ⟨fun n => (f n).val, rfl, fun n => Classical.choose_spec (next (f n))⟩

def Diverges (i : Tm S) :=
  ∀ X a xs, ∀ ⦃m⦄, Red (feed (app (app i X) a) xs) m → Endless m

theorem divergence (h : ¬ Exposes i) : Diverges i := by
  intro X a xs m p
  apply infinite
  rintro ⟨_, q, z⟩
  exact h ⟨X, a, xs, _, p.trans q, z⟩

theorem nfStop (h : NF m) : Stop m := by
  intro n p
  induction p with
  | root => cases h with | app _ _ u => exact u rfl
  | left _ ih => cases h with | app u _ _ => exact ih u

def Normalizes (m : Tm S) := ∃ n, Red m n ∧ NF n

theorem Normalizes.applyVar (h : Normalizes m) (j : Nat) :
    Normalizes (app m (var j)) := by
  obtain ⟨n, p, v⟩ := h
  by_cases g : NotFn n
  · exact ⟨_, .app p .refl, .app v .var (g _ _)⟩
  apply Classical.byContradiction
  intro no
  apply g
  rintro A b rfl
  cases v with
  | lam _ y =>
    exact no ⟨_, (Red.app p (.refl (t := var j))).trans .beta,
      y.inst .var (by intro _ _ z; cases z)⟩

theorem fromNormal (h : Normalizes i) : Exposes i := by
  obtain ⟨_, p, t⟩ := (h.applyVar 0).applyVar 1
  exact ⟨var 0, var 1, [], _, p, nfStop t⟩

theorem normalIff (r : Rules P e) (d : D P [] i (H e)) :
    Normalizes i ↔ Exposes i :=
  ⟨fromNormal, fun h => ⟨_, (closed r d).mp h, (ClosedReturn.fixed r).2.1⟩⟩

end FrontierResearch.IdentityHead
