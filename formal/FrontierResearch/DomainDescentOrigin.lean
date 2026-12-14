import FrontierResearch.DomainDescentDemand

namespace FrontierResearch.DomainDescent
open Tm Regular
open ContextStep (sh)
open NormalTelescope (prod abs)
open HeadCall (CanType)
open FreshApplied (Fresh Chain)
open ResidualCall (Source From)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z : List (Tm S)} {e p q s t o : S}
  {A T U V W E : Tm S} {u v a b d g h m n w x y z : Tm S} {σ : Nat → Tm S} {i j k : Nat}
  {H : Source S}

/-- Applications in the C096 route are copies applied to their
    own variables. Keep the exact split of the original telescope. -/
def slot (Γ : List (Tm S)) (A b : Tm S) : Source S :=
  ⟨A :: Γ, sh A, b.ren (under Nat.succ), var 0⟩

def Original (P : Spec S) (e : S) (Z : List (Tm S)) (E : Tm S) (H : Source S) :=
  ∃ Γ A Δ, Z = Δ ++ A :: Γ ∧ H = slot Γ A (abs Δ E) ∧
    R P H.ctx H.term (prod Δ (sort e))

def Tracked (P : Spec S) (e : S) (Z : List (Tm S)) (E : Tm S)
    (Γ : List (Tm S)) (m n : Tm S) :=
  ∃ H, Original P e Z E H ∧ Head P H Γ m n

theorem chainProd (Z : List (Tm S)) (e : S) : Chain e (prod Z (sort e)) := by
  suffices ∀ {T}, Chain e T → Chain e (prod Z T) from this .last
  induction Z with
  | nil => exact id
  | cons _ _ i => exact fun t => i (.prod t)

theorem Original.chain (h : Original P e Z E H) (t : From P H Γ A b a) :
    ∃ T, D P Γ (app (lam A b) a) T ∧ Chain e T := by
  obtain ⟨_, _, Δ, _, _, x⟩ := h
  obtain ⟨σ, d, u, v, w⟩ := t
  exact ⟨_, Subject.reduction (transport (Subject.sound x) d) (.app (.lam u v) w),
    (chainProd Δ e).sub σ⟩

theorem Original.unique (w : Fresh P e) (h : Original P e Z E H) (t : From P H Γ A b a)
    (d : D P Γ (app (lam A b) a) T) (x : D P Γ (b.inst a) U) : Conv T U := by
  obtain ⟨V, y, g⟩ := h.chain t
  have eq : ∀ {m W}, D P Γ m V → D P Γ m W → Conv V W := by
    intro m W v z
    apply Classical.byContradiction
    intro k
    obtain ⟨p, q, n, j, s, _⟩ := FreshApplied.clash v z k
    have o : e = p := FreshApplied.Ends.unique ⟨_, .refl, g⟩ s
    subst p
    exact n (w.isolated _ (FreshApplied.flipJoint j)).symm
  exact (eq y d).symm.trans (eq (Subject.reduction y .beta) x)

theorem Original.none (w : Fresh P e) (h : Original P e Z E H) (t : From P H Γ A b a)
    (d : R P Γ (app (lam A b) a) T) (k : ¬ Repair.Infer P Γ (b.inst a) T) :
    ¬ CanType P Γ (b.inst a) := by
  rintro ⟨_, y⟩
  exact noConv k y (h.unique w t (Subject.sound d) (Subject.sound y))

end FrontierResearch.DomainDescent
