import FrontierResearch.BareResult
import FrontierResearch.ContextInput

namespace FrontierResearch.DeferredSort
open Tm Regular BareResult
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {T U V X Y A B L m a b f : Tm S} {s p q : S} {n k : Nat} {σ : Nat → Tm S}

/-- Dropping n and k local binders leaves exactly the same prefix.
    A variable declared there must remain at that position. -/
structure Over (n k : Nat) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  base : Γ.drop n = Δ.drop k
  fixed : ∀ i, σ (i+n) = var (i+k)

theorem Over.lifted (e : Over n k Γ Δ σ) :
    Over (n+1) (k+1) (A :: Γ) (X :: Δ) (lift σ) := by
  refine ⟨e.base, fun i => ?_⟩
  change (σ (i+n)).ren Nat.succ = _
  rw [e.fixed]
  rfl

/-- Only a codomain with a real use in a product needs repair. The
    assignment U has an inhabitant, but no sorting is assumed for U. -/
def Need (P : Spec S) (Γ : List (Tm S)) (U : Tm S) : Prop :=
  ∀ ⦃Δ L T m p q s⦄, Γ = L :: Δ → R P Δ L (sort p) → P.rule p q s →
    R P Γ T (sort q) → Red T U → R P Γ m U →
    ∃ V, Red U V ∧ R P Γ V (sort q)

/-- Even the final context must extend the original prefix. -/
def Safe (P : Spec S) (n : Nat) (Γ : List (Tm S)) (T : Tm S) : Prop :=
  ∀ ⦃Δ k σ⦄, MapTo P .ordinary Γ Δ σ → Over n k Γ Δ σ →
    ∀ ⦃U⦄, ListAt P Δ (T.sub σ) U → 0 < k → Need P Δ U

theorem Safe.change (h : Safe P n Γ T) (c : Conv T U) : Safe P n Γ U :=
  fun _ _ σ e w _ l => h e w (l.change (convSub c σ))

theorem Safe.move (h : Safe P n Γ T) (e : MapTo P .ordinary Γ Δ σ)
    (w : Over n k Γ Δ σ) : Safe P k Δ (T.sub σ) := by
  intro Ξ j τ g v
  rw [sub_sub]
  have z : MapTo P .ordinary Γ Ξ (fun i => (σ i).sub τ) := by
    refine ⟨g.valid, ?_⟩
    intro i M l
    rw [← sub_sub]
    exact transport (e.vars l) g
  apply h z
  exact ⟨w.base.trans v.base, fun i => by rw [w.fixed]; exact v.fixed i⟩

theorem Safe.apply (h : Safe P n Γ (pi A B)) (a : D P Γ m A) :
    Safe P n Γ (B.inst m) := by
  intro Δ k σ e w U r
  rw [sub_inst] at r
  exact h e w (.arg (.red .refl) (transport a e) r)

theorem Safe.here (h : Safe P n Γ T) (more : 0 < n)
    (v : Valid P .ordinary Γ) : Need P Γ T := by
  have z : MapTo P .ordinary Γ Γ var :=
    ⟨v, fun l => by rw [sub_id]; exact v.vars l⟩
  exact h z (k := n) ⟨rfl, fun _ => rfl⟩ (.nil (.red (by rw [sub_id]; exact .refl))) more

/-- In a pure reduction at the tip, keep only the future obligation.
    The codomain constructor instead remembers each unchanged binder. -/
inductive Tail (P : Spec S) : Nat → List (Tm S) → Tm S → Tm S → Prop
  | same {n Γ T : _} : Tail P n Γ T T
  | tip {n Γ T U : _} : Red T U → Safe P n Γ U → Tail P n Γ T U
  | cod {n Γ A B E s : _} : D P Γ A (sort s) →
      Tail P (n+1) (A :: Γ) B E → Tail P n Γ (pi A B) (pi A E)

theorem Tail.red (h : Tail P n Γ T U) : Red T U := by
  induction h with
  | same => exact .refl
  | tip r => exact r
  | cod _ _ i => exact .pi .refl i

theorem Tail.move (h : Tail P n Γ T U) (e : MapTo P .ordinary Γ Δ σ)
    (w : Over n k Γ Δ σ) : Tail P k Δ (T.sub σ) (U.sub σ) := by
  induction h generalizing k Δ σ with
  | same => exact .same
  | tip r h => exact .tip (r.sub _) (h.move e w)
  | cod g _ i =>
    have d := transport g e
    exact .cod d (i (extend e d) w.lifted)

private theorem narrow (h : D P Γ A (sort s)) (r : Red A X) :
    MapTo P .ordinary (A :: Γ) (X :: Γ) var := by
  have d := Subject.reduction h r
  refine ⟨(valid d).extend d, ?_⟩
  intro i U l
  rw [sub_id]
  cases l with
  | zero => exact .conv rfl (.start d) (.wk h d) (.symm (.red (r.ren _)))
  | succ g => exact .wk ((valid d).vars g) d

theorem Tail.project (h : Tail P n Γ T U) (r : Red T V) :
    ∃ W, Tail P n Γ V W ∧ Red U W := by
  induction h generalizing V with
  | same => exact ⟨_, .same, r⟩
  | tip l h =>
    obtain ⟨_, a, b⟩ := ((Conv.red r).symm.trans (.red l)).join
    exact ⟨_, .tip a (h.change (.red b)), b⟩
  | @cod n Γ A B E s g _ i =>
    obtain ⟨_, _, rfl, l, t⟩ := r.pi_inv
    obtain ⟨_, a, b⟩ := i t
    have z := a.move (k := n+1) (narrow g l) ⟨rfl,fun _ => rfl⟩
    rw [sub_id, sub_id] at z
    exact ⟨_, .cod (Subject.reduction g l) z, .pi l b⟩

theorem Tail.up (h : Tail P n Γ T U) (d : R P Γ A (sort s)) :
    Tail P (n+1) (A :: Γ) (T.ren Nat.succ) (U.ren Nat.succ) := by
  let σ := fun i => (var (i+1) : Tm S)
  have a := Subject.sound d
  have e : MapTo P .ordinary Γ (A :: Γ) σ := by
    refine ⟨(valid a).extend a, ?_⟩
    intro i X l
    unfold σ
    rw [← ren_as_sub]
    exact .wk ((valid a).vars l) a
  rw [ren_as_sub, ren_as_sub]
  exact h.move e ⟨rfl,fun _ => rfl⟩

end FrontierResearch.DeferredSort
