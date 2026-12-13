import FrontierResearch.RuleRoute
import FrontierResearch.RuleColour
import FrontierResearch.Directed

namespace FrontierResearch.Barrier
open Tm Regular Uniqueness Spines Alternating Interval RuleColour RuleRoute
universe u
variable {S : Type u} {P : Spec S} {B : Bounds P} {K J : Pool S} {x y : Node S}
  {Γ Δ Ξ : List (Tm S)} {A E T U X a : Tm S} {s t : S} {ρ : Nat → Nat}
  {σ τ : Nat → Tm S} {args : List (Tm S)}

/-- One sorting at the common product supplies both successors. -/
theorem advance (v : AtSort P Γ T s) (q : Conv T (pi A E)) (d : D P Γ a A) :
    ∃ p r, P.rule p r s ∧ AtSort P Γ A p ∧ AtSort P Γ (E.inst a) r := by
  obtain ⟨_, k, u⟩ := v
  obtain ⟨_, l, w⟩ := (k.symm.trans q).join
  obtain ⟨_, _, rfl, al, be⟩ := w.pi_inv
  cases view (Subject.reduction u l) with
  | prod dl de rule eq =>
    cases sortEq eq
    have h := instantiate de (.conv rfl d dl (.red al))
    exact ⟨_, _, rule, ⟨_, .red al, dl⟩, ⟨_, .red (be.sub (single a)), h⟩⟩

/-- A missing list contains a missing argument. To reach it, follow
    codomains until the one move into the domain. -/
theorem missing (v : AtSort P Γ T s) (w : Spine P (usePool K) Γ T args U)
    (n : ¬ Spine P (usePool J) Γ T args U) :
    ∃ y t, K y ∧ ¬ J y ∧ AtSort P y.ctx y.type t ∧ Path P s t true := by
  induction w generalizing s with
  | nil c => exact (n (.nil c)).elim
  | @cons _ a A E _ _ _ c d g i _ ih =>
    obtain ⟨_, _, r, u, z⟩ := advance v c g
    by_cases k : usePool J Γ a A
    · obtain ⟨y, t, h, f, b, w⟩ := ih z (fun j => n (.cons c d g k j))
      exact ⟨y, t, h, f, b, (Path.cod .nil r).append w⟩
    · exact ⟨⟨Γ, a, A⟩, _, i, k, u, .dom .nil r⟩

theorem follow (e : Edge B x y) (v : AtSort P x.ctx x.type s) :
    ∃ t, AtSort P y.ctx y.type t ∧ Path P s t true := by
  obtain ⟨M, _, _, _, h, no⟩ := e
  apply Classical.byContradiction
  intro bad
  apply no
  refine ⟨h.1, h.2.1, ?_⟩
  intro Δ ρ w args U path
  apply h.2.2 w
  apply Classical.byContradiction
  intro n
  obtain ⟨_, c, k⟩ := v
  have u : AtSort P Δ (x.type.ren ρ) s := ⟨_, convRen c ρ, w.ordinary k⟩
  obtain ⟨z, t, i, j, d, p⟩ := missing u path n
  cases i.resolve_left j
  exact bad ⟨t, d, p⟩

def Live (B : Bounds P) (s : S) := ∃ x, Gap B x ∧ AtSort P x.ctx x.type s

/-- No new list becomes available, even after substituting ordinary
    terms for the free variables. -/
def Clear (B : Bounds P) (Γ : List (Tm S)) (T : Tm S) :=
  ∀ ⦃Δ σ⦄, MapTo P .ordinary Γ Δ σ → ∀ ⦃args U⦄,
    Spine P (usePool B.hi) Δ (T.sub σ) args U → Spine P (usePool B.lo) Δ (T.sub σ) args U

theorem dead (h : D P Γ T (sort s)) (n : ∀ ⦃t⦄, Reach P s t → ¬ Live B t) :
    Clear B Γ T := by
  intro Δ σ e args U w
  apply Classical.byContradiction
  intro no
  have z : AtSort P Δ (T.sub σ) s := ⟨_, .red .refl, transport h e⟩
  obtain ⟨y, t, k, l, r, p⟩ := missing z w no
  exact n ⟨_, p⟩ ⟨y, ⟨k,l⟩, r⟩

theorem leaf (s : S) : Clear B Γ (sort s) := by
  intro Δ σ e args U path
  cases path with
  | nil c => exact .nil c
  | cons c =>
    obtain ⟨_, u, v⟩ := c.join
    obtain ⟨_, _, rfl, _⟩ := v.pi_inv
    cases u.fromSort

theorem Clear.change (h : Clear B Γ T) (c : Conv X T) : Clear B Γ X := by
  intro Δ σ e args U w
  have q := convSub c σ
  exact (h e (w.change q.symm)).change q

theorem one (h : D P Γ a A) : MapTo P .ordinary (A :: Γ) Γ (single a) := by
  refine ⟨valid h, ?_⟩
  intro i U k
  cases k with
  | zero => rw [← Tm.inst, inst_ren_succ]; exact h
  | succ k => rw [← Tm.inst, inst_ren_succ]; exact (valid h).vars k

theorem Clear.sub (h : Clear B Γ T) (e : MapTo P .ordinary Γ Δ σ) :
    Clear B Δ (T.sub σ) := by
  intro Ξ τ f
  rw [sub_sub]
  apply h
  refine ⟨f.valid, ?_⟩
  intro i U k
  rw [← sub_sub]
  exact transport (e.vars k) f

/-- A high argument at a clear type passes every high test after
    renaming, because it already passes all low tests. -/
theorem lower (t : Tight B) (h : B.hi x) (g : Clear B x.ctx x.type) : B.lo x := by
  have f := t.exactly.2 h
  refine t.exactly.1 ⟨f.1, f.2.1, ?_⟩
  intro Δ ρ w args U path v r
  apply f.2.2 w _ r
  have e : MapTo P .ordinary x.ctx Δ (fun i => var (ρ i)) := by
    refine ⟨⟨fun a => Subject.sound (w.valid.sorts a),
      fun k => Subject.sound (w.valid.vars k)⟩, ?_⟩
    intro i A k
    rw [← ren_as_sub]
    exact w.ordinary ((valid f.1).vars k)
  rw [ren_as_sub] at path ⊢
  exact g e path

theorem Clear.here (h : Clear B Γ T) (v : Valid P .ordinary Γ)
    (path : Spine P (usePool B.hi) Γ T args U) : Spine P (usePool B.lo) Γ T args U := by
  have e : MapTo P .ordinary Γ Γ var := by
    refine ⟨v, ?_⟩
    intro i X k
    rw [sub_id]
    exact v.vars k
  have g := h e (args := args) (U := U)
  rw [sub_id] at g
  exact g path

theorem product (t : Tight B) (d : D P Γ A (sort s))
    (a : Clear B Γ A) (b : Clear B (A :: Γ) E) : Clear B Γ (pi A E) := by
  intro Δ σ e args U path
  cases path with
  | nil c => exact .nil c
  | @cons _ j X Y _ _ _ c p k h tail =>
    obtain ⟨l, r⟩ := piParts (A := A.sub σ) (B := E.sub (lift σ)) c
    have z : D P Δ j (A.sub σ) := .conv rfl k (transport d e) l.symm
    have u := (b.sub (extend e (transport d e))).sub (one z)
    have q : Conv ((E.sub (lift σ)).inst j) (Y.inst j) := convSub r (single j)
    exact .cons c p k (lower t (x := ⟨Δ,j,X⟩) h ((a.sub e).change l.symm))
      ((u.change q.symm).here (valid z) tail)

end FrontierResearch.Barrier
