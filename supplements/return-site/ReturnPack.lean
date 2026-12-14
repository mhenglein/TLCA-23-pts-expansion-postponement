import FrontierResearch.DomainDescentEdge

namespace FrontierResearch.ReturnSite
open Tm Regular
open ContextStep (sh underOne)
open HeadCall (CanType Recover)
open NormalTelescope (Rules)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q s : S}
  {A B T U V L a b c m n z : Tm S}

/-- An arbitrary typed term in a fixed argument position of a type of sort e.
    Reduction can change m but cannot discard its position. -/
def store (e : S) (B m : Tm S) := pi (pi B (sort e)) (app (var 0) (sh m))

theorem storeSort (r : Rules P e) (x : R P Γ m B) (y : R P Γ B (sort p)) :
    R P Γ (store e B m) (sort e) := by
  have f := Has.prod y ((valid x).extend y |>.sorts r.ax) (r.rule _)
  exact .prod f (.app (B := sort e) (.start f) (.wk x f)) (r.rule _)

theorem storeInst (e : S) (B m a : Tm S) :
    (store e B m).inst a = store e (B.inst a) (m.inst a) := by
  unfold store sh inst
  simp only [sub, sub_ren_succ]
  rfl

theorem readStore (v : Valid P .only Γ) (h : Recover P Γ (store e B m)) :
    Recover P Γ m := by
  obtain ⟨_, d, _, x⟩ := h
  obtain ⟨_, _, rfl, _, g⟩ := d.pi_inv
  obtain ⟨_, rfl, l⟩ := ContextForce.spine g
  obtain ⟨_, q⟩ := codomain x
  obtain ⟨_, _, _, a, _⟩ := Pair.appInv q
  exact ContextForce.drop v ⟨_, l, _, a⟩

theorem storeLoss (v : Valid P .only Γ) (n : ¬ Recover P Γ (b.inst a)) :
    ¬ Recover P Γ ((store e B b).inst a) := by
  rw [storeInst]
  exact fun h => n (readStore v h)

end FrontierResearch.ReturnSite
