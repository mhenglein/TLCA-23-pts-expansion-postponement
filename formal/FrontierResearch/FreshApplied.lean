import FrontierResearch.AppliedHoleFinal

namespace FrontierResearch.FreshApplied
open Tm Regular
open Uniqueness (view piParts)
open SortPaths (Joint)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q r t : S}
  {A B T U f g b c a d m n z w : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

structure Fresh (P : Spec S) (e : S) : Prop extends base : NormalTelescope.Rules P e where
  isolated : ∀ q, Joint P q e → q = e

theorem flipJoint (j : Joint P p q) : Joint P q p := by
  induction j with
  | diag => exact .diag _
  | ax a b => exact .ax b a
  | prod x y _ _ i j => exact .prod y x i j

theorem outside (w : Fresh P e) (j : Joint P p q) (n : p ≠ q) : p ≠ e ∧ q ≠ e := by
  constructor
  · intro h
    subst p
    exact n (w.isolated _ (flipJoint j)).symm
  · intro h
    subst q
    exact n (w.isolated _ j)

inductive Chain (p : S) : Tm S → Prop where
  | last : Chain p (sort p)
  | prod {A B : Tm S} : Chain p B → Chain p (pi A B)

theorem Chain.red (h : Chain p T) (d : Red T U) : Chain p U := by
  induction h generalizing U with
  | last => cases d.fromSort; exact .last
  | prod _ j =>
    obtain ⟨_, _, rfl, _, r⟩ := d.pi_inv
    exact .prod (j r)

theorem Chain.sub (h : Chain p T) (σ : Nat → Tm S) : Chain p (T.sub σ) := by
  induction h generalizing σ with
  | last => exact .last
  | prod _ j => exact .prod (j _)

theorem Chain.unique (x : Chain p T) (y : Chain q T) : p = q := by
  induction x with
  | last => cases y; rfl
  | prod _ j => cases y with | prod z => exact j z

def Ends (T : Tm S) (p : S) := ∃ U, Red T U ∧ Chain p U

theorem Ends.change (h : Ends T p) (v : Conv T U) : Ends U p := by
  obtain ⟨_, r, t⟩ := h
  obtain ⟨_, l, k⟩ := (v.symm.trans (.red r)).join
  exact ⟨_, l, t.red k⟩

theorem Ends.unique (x : Ends T p) (y : Ends T q) : p = q := by
  obtain ⟨_, r, t⟩ := x
  obtain ⟨_, l, k⟩ := y
  obtain ⟨_, g, h⟩ := ((Conv.red r).symm.trans (.red l)).join
  exact (t.red g).unique (k.red h)

theorem Ends.up (h : Ends B p) : Ends (pi A B) p := by
  obtain ⟨_, t, k⟩ := h
  exact ⟨_, .pi .refl t, .prod k⟩

theorem Ends.call (h : Ends (pi A B) p) (a : Tm S) : Ends (B.inst a) p := by
  obtain ⟨_, t, k⟩ := h
  obtain ⟨_, _, rfl, _, v⟩ := t.pi_inv
  cases k with
  | prod g => exact ⟨_, v.sub _, g.sub _⟩

def Clash (P : Spec S) (T U : Tm S) :=
  ∃ p q, p ≠ q ∧ Joint P p q ∧ Ends T p ∧ Ends U q

theorem paired (v : Conv (sort p) T) (w : Conv (sort q) U)
    (j : Joint P p q) (n : ¬ Conv T U) : Clash P T U := by
  refine ⟨_, _, ?_, j, Ends.change ⟨_, .refl, .last⟩ v, Ends.change ⟨_, .refl, .last⟩ w⟩
  rintro rfl
  exact n (v.symm.trans w)

/-- Incompatible ordinary assignments must end in different jointly
    possible sorts. There is no promise of normal product domains. -/
theorem clash (g : D P Γ m T) (h : D P Γ m U) (n : ¬ Conv T U) : Clash P T U := by
  induction m generalizing Γ T U with
  | var =>
    cases view g with
    | varAt a x =>
      cases view h with
      | varAt b y =>
        cases Uniqueness.lookupEq a b
        exact (n (x.symm.trans y)).elim
  | sort =>
    cases view g with
    | ax a x =>
      cases view h with
      | ax b y => exact paired x y (.ax a b) n
  | pi =>
    cases view g with
    | prod a b r x =>
      cases view h with
      | prod d e t y => exact paired x y (.prod r t
          (SortPaths.joint a d (.red .refl)) (SortPaths.joint b e (.red .refl))) n
  | lam _ _ _ j =>
    cases view g with
    | abs d _ x =>
      cases view h with
      | abs e _ y =>
        obtain ⟨_, _, k, v, p, q⟩ := j d e
          (fun c => n (x.symm.trans ((Uniqueness.piCod _ c).trans y)))
        exact ⟨_, _, k, v, p.up.change x, q.up.change y⟩
  | app f a i _ =>
    cases view g with
    | app d _ x =>
      cases view h with
      | app e _ y =>
        obtain ⟨_, _, k, v, p, q⟩ := i d e
          (fun c => n (x.symm.trans ((convSub (piParts c).2 (single a)).trans y)))
        exact ⟨_, _, k, v, (p.call a).change x, (q.call a).change y⟩

end FrontierResearch.FreshApplied
