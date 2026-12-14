import FrontierResearch.DeferredSortTest

namespace FrontierResearch.DeferredSort.Control
open Tm Regular BareResult
open Delay (P star)
open Uniqueness SortArgument

-- In h:(★ → ★) → ★ let N = ★ → h (λz:★.z), and hide N in W.
def H : Tm Unit := pi (pi star star) star
def leaf (i : Nat) : Tm Unit := app (var i) (lam star (var 0))
def arrow (i : Nat) := pi star ((leaf i).ren Nat.succ)
abbrev N := arrow 0
def W := app (lam star (N.ren Nat.succ)) star

private theorem fixed {i U} (r : Red (leaf i) U) : U = leaf i := by
  obtain ⟨_,rfl,t⟩ := ContextForce.spine r
  obtain ⟨_,_,rfl,x,y⟩ := Root.fromLam t
  cases x.fromSort
  cases Bare.var.fixed y
  rfl

private theorem clean {i Δ U} (l : ListAt P Δ (arrow i) U) :
    ∃ V, Red U V ∧ NoAppliedBody V := by
  cases l with
  | nil c =>
    obtain ⟨_,r,t⟩ := c.join
    obtain ⟨_,_,rfl,a,b⟩ := r.pi_inv
    cases a.fromSort
    cases fixed (i := i+1) b
    exact ⟨_,t, trivial, trivial, trivial, trivial, trivial⟩
  | @arg _ _ A E a c _ t =>
    have b : Conv ((leaf i).ren Nat.succ) E := (piParts c).2
    have u := convSub b (single a)
    change Conv (((leaf i).ren Nat.succ).inst a) (E.inst a) at u
    rw [inst_ren_succ] at u
    cases t.change u with
    | nil v =>
      obtain ⟨_,r,t⟩ := v.join
      cases fixed r
      exact ⟨_,t, trivial, trivial, trivial, trivial⟩
    | arg v =>
      obtain ⟨_,r,t⟩ := v.join
      cases fixed r
      obtain ⟨_,_,e,_⟩ := t.pi_inv
      cases e

private theorem ws : Red W N := .beta (b := N.ren Nat.succ)

private theorem typed : R P [H] N star := by
  have s : R P [] star star := .ax trivial
  have f : R P [] (pi star star) star := .prod s (.wk s s) trivial
  have h : R P [] H star := .prod f (.wk s f) trivial
  have a : R P [H] star star := .wk s h
  have i : R P [H] (lam star (var 0)) (pi star star) :=
    .abs (.start a) (.wk f h)
  have t : R P [H] (leaf 0) star := .app (B := star) (.start h) i
  exact .prod a (.wk t a) trivial

/-- The stronger old test fails at zero arguments. The new one
    works at every stop, including the call returning h (λz:★.z). -/
theorem strict :
    R P [H] W star ∧ R P [H] N star ∧ Red W N ∧
    Safe P 0 [H] W ∧ ¬ Stable P 0 [H] W := by
  have a : R P [H] star star := (valid typed).sorts trivial
  have w : R P [H] W star := .app (B := star)
    (.abs (.wk typed a) (.prod (u := ()) a (.wk a a) trivial)) a
  refine ⟨w, typed, ws, Safe.change ?_ (Conv.red ws).symm, ?_⟩
  · apply ofSyntax (functionalReforms Reflection.oneSort.1)
    intro Δ k σ _ over _ U l
    have b : σ 0 = var k := by simpa using over.fixed 0
    simp only [N, arrow, leaf, Tm.ren, Tm.sub, lift, b] at l
    exact clean (i := k) l
  · intro bad
    obtain ⟨_,r,t⟩ := (bad.change (.red ws)).here (valid (Subject.sound typed))
    obtain ⟨_,_,rfl,_,u⟩ := r.pi_inv
    cases fixed (i := 1) u
    cases t with | prod _ x => cases x with | app _ y => cases y

/-- Even a variable cannot in general keep the old assignment. -/
theorem changed :
    (∃ U, Red (W.ren Nat.succ) U ∧ R P [N,H] (var 0) U) ∧
    ¬ R P [N,H] (var 0) (W.ren Nat.succ) := by
  refine ⟨move strict.2.2.2.1 (.red ws) (.start strict.1) typed, ?_⟩
  intro h
  obtain ⟨_,_,e,_⟩ := (Pair.varInv h .zero).pi_inv
  cases e

end FrontierResearch.DeferredSort.Control
