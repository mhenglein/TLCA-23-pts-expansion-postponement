import WorldFundamental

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

open NormalTelescope (enrich system)

theorem start : Args P [] [] var :=
  ⟨empty P, fun l => by cases l⟩

theorem sufficient (r : Rules P e) (h : Incl (high P) (low P)) : EP P := by
  apply Classical.byContradiction
  intro no
  obtain ⟨A, x, bad⟩ := loss r no
  have q : Check P (low P) [] (A.sub var) ((sort e).sub var) :=
    fundamental h (enrich (Subject.sound x)) start
  rw [sub_id, sub_id] at q
  exact bad (aliveOfHandles (q.empty (endSort P _ e)))

theorem collapse (ep : EP P) : Incl (high P) (low P) := by
  intro x a
  refine close P ⟨a.typed, a.sorted, a.good, ?_⟩
  intro Δ ρ w args U path _
  exact (Spines.necessary ep).reflect (w.ordinary a.typed) |>.here w.world.valid
    (path.mono (fun u => u.typed))

theorem pools (r : Rules P e) : EP P ↔ Incl (high P) (low P) :=
  ⟨collapse, sufficient r⟩

theorem criterion (r : Rules P e) : EP P ↔ Accepts P e :=
  ⟨acceptsOfEP r, fun ok => sufficient r (promote r ok)⟩

theorem globalEP : (∀ (I : Type u) (Q : Spec I), EP Q) ↔ EP system := by
  classical
  apply Decidable.not_iff_not.mp
  exact UpperCall.universal.literal.trans (UpperCall.criterion NormalTelescope.rules).literal.symm

theorem universal : (∀ (I : Type u) (Q : Spec I), EP Q) ↔ Accepts system none :=
  globalEP.trans (criterion NormalTelescope.rules)

theorem single : EP Delay.P ↔ Accepts Delay.P () :=
  criterion NormalTelescope.starRules

end FrontierResearch.ClosedWorld
