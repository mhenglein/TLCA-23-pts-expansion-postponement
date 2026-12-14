import FrontierResearch.InteriorSupplyOrigin

namespace FrontierResearch.InteriorSupply
open Tm Regular
open NormalTelescope (Supply feed)
open HeadCall (CanType Recover)
open ExtraArgument.Fixed (NF)
open ResidualCall (Block Fits Answer)
open DomainDescent (Good Safe)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ₁ Ξ₂ : List (Tm S)} {e p q s t : S}
  {A B L V E : Tm S} {u v a c d f g h n r w x y z : Tm S} {σ : Nat → Tm S} {k l : Nat}

/-- Inversion of any surviving retained redex. -/
def Miss (P : Spec S) (Γ : List (Tm S)) (A L c a : Tm S) :=
  ∃ B V p, R P Γ (pi L B) (sort p) ∧ R P (L :: Γ) c B ∧ R P Γ a V ∧ Red L V ∧
    R P Γ (redex L c a) (B.inst a) ∧ ¬ Recover P Γ (c.inst a) ∧
    ¬ Answer P Γ a L ∧ Block P Γ L V ∧ L ≠ V ∧ ¬ NF L ∧ ¬ Good P L ∧ ¬ Safe P A

theorem miss (s : Red (A.sub σ) L) (x : CanType P Γ (redex L c a))
    (k : ¬ Recover P Γ (c.inst a)) : Miss P Γ A L c a := by
  obtain ⟨_, t⟩ := x
  obtain ⟨V, _, f, y, _⟩ := Pair.appInv t
  obtain ⟨_, _, r, u, p⟩ := Repair.generation f
  obtain ⟨_, _, eq, l, _⟩ := r.pi_inv
  cases eq
  obtain ⟨_, q⟩ := domain p
  have h : ¬ Answer P Γ a L := by
    intro z
    obtain ⟨_, _, w⟩ := (ResidualCall.replace u z).finish
    exact k ⟨_, .refl, _, w⟩
  have different : L ≠ V := fun e => h ⟨_, ⟨.red l, by rw [e]; exact Fits.same.win⟩, y⟩
  exact ⟨_, _, _, p, u, y, l, .app (.reduce rfl (.abs u p) (.pi l .refl)) y, k, h,
    ResidualCall.cannotAgree h y (.red l), different, fun g => different (g.frozen l).symm,
    fun z => h ⟨_, DomainDescent.fits z (Subject.sound q) (.red l), y⟩, fun z => h (z s q l y)⟩

def Survives (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) (E A L c : Tm S) :=
  Red (ann Δ σ A) L ∧ Red (inner Δ σ E) c ∧
    CanType P Γ (feed Δ σ (redex L c (σ Δ.length))) ∧
    Miss P Γ A L c (σ Δ.length) ∧ NoPrefix P Γ Δ σ (c.inst (σ Δ.length))

theorem survives (d : Supply P Δ Γ σ) (v : NF (σ Δ.length))
    (t : Red (stage (Δ ++ [A]) σ E) n) (u : CanType P Γ n)
    (h : NoPrefix P Γ Δ σ (residual Δ σ E)) :
    ∃ L c, n = feed Δ σ (redex L c (σ Δ.length)) ∧ Survives P Γ Δ σ E A L c := by
  rw [before] at t
  have bad : ¬ Red (feed Δ σ ((inner Δ σ E).inst (σ Δ.length))) n := by
    intro g
    rw [contractum] at g
    exact h (Ξ₁ := []) (Ξ₂ := Δ) rfl ⟨_, g, u⟩
  obtain ⟨L, c, k, l, rfl⟩ := retained d v t bad
  have p := l.sub (single (σ Δ.length))
  rw [← inst, contractum] at p
  have a : NoPrefix P Γ Δ σ (c.inst (σ Δ.length)) := h.reduced p
  exact ⟨_, _, rfl, k, l, u, miss k (remove u) a.bare, a⟩

end FrontierResearch.InteriorSupply
