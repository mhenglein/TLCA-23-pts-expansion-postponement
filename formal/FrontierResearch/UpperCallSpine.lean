import FrontierResearch.UpperCallExpansion
import FrontierResearch.WrapTransfer

namespace FrontierResearch.UpperCall
open Tm Regular
open Spines (Safe Future Spine feed)
open FirstGap (Upper)
open ExtraArgument.Fixed (NF)
open Root (Handles)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {p s t : S} {A X T U V W J : Tm S}
  {b c d f g h n r w x : Tm S} {args : List (Tm S)} {ρ : Nat → Nat} {i k : Nat}

theorem weaken (x : R P Γ X (sort s)) : Future P Γ (X :: Γ) Nat.succ :=
  ⟨(valid x).extend x, fun d => .wk d (Subject.sound x), fun d => .wk d x⟩

theorem varStuck (i : Nat) : Spines.Stuck (var i : Tm S) := by
  intro A b h
  cases NF.var.frozen h

theorem varHandles (h : R P Γ (var i) T) : Handles P Γ (var i) T := by
  intro n p
  cases NF.var.frozen p
  exact ⟨_, _, .refl, .refl, h⟩

theorem variableSafe (h : R P Γ (var i) T) : Safe P (Upper P) Γ (var i) T := by
  intro Δ ρ w
  exact GapTerm.stuck w.valid (varStuck _) (varHandles (w.only h))

theorem moveList (w : Future P Γ Δ ρ) (p : Spine P (Upper P) Γ T args U) :
    Spine P (Upper P) Δ (T.ren ρ) (args.map (·.ren ρ)) (U.ren ρ) := by
  induction p with
  | nil c => exact .nil (Spines.convRen c _)
  | cons c d da h _ i =>
    rw [ren_inst] at i
    exact .cons (Spines.convRen c _) (w.ordinary d) (w.ordinary da) (FirstGap.future h w) i

theorem canonical {J : Spines.Class S} (p : Spine P J Γ T args U) (d : D P Γ T (sort s)) :
    ∃ V t, Conv U V ∧ D P Γ V (sort t) ∧ Spine P J Γ T args V := by
  induction p generalizing s with
  | nil c => exact ⟨_, _, c.symm, d, .nil (.red .refl)⟩
  | cons c dp da h _ i =>
    obtain ⟨_, r⟩ := codomain dp
    obtain ⟨_, _, k, v, g⟩ := i (instantiate r da)
    exact ⟨_, _, k, v, .cons c dp da h g⟩

theorem applyList (p : Spine P (Upper P) Γ T args U) (d : D P Γ f T)
    (x : D P Γ W (sort t)) (c : Conv U W) : D P Γ (feed f args) W := by
  induction p generalizing f with
  | nil k => exact .conv rfl d x (k.trans c)
  | cons k dp da _ _ i => exact i (.app (.conv rfl d dp k) da) c

end FrontierResearch.UpperCall
