import FrontierResearch.FreshSpine

namespace FrontierResearch.FreshDomain
open Tm Regular Spines Alternating Interval NeutralImage FreshSpine
universe u
variable {S : Type u} {P : Spec S} {I : Bounds P} {Γ : List (Tm S)}
  {m T W A E : Tm S} {n : Nat} {t : S}

private theorem joinPi (r : Red T (pi A E)) (c : Conv T W) :
    ∃ X Y, Red W (pi X Y) ∧ Red A X ∧ Red E Y := by
  obtain ⟨_, u, v⟩ := (c.symm.trans (.red r)).join
  obtain ⟨_, _, rfl, a, b⟩ := v.pi_inv
  exact ⟨_, _, u, a, b⟩

/-- The same number of codomain steps works from any convertible type. -/
theorem change (h : Risk n T) (c : Conv T W) : Risk n W := by
  induction h generalizing W with
  | product r d =>
    obtain ⟨_, _, u, a, _⟩ := joinPi r c
    exact .product u (toPiOfConv (.symm (.red a)) d)
  | bound r d i =>
    obtain ⟨_, _, u, a, _⟩ := joinPi r c
    obtain ⟨_, v, z⟩ := ((Conv.red a).symm.trans (.red d)).join
    rw [variableOnly z] at v
    exact .bound u v i
  | next r _ ih =>
    obtain ⟨_, _, u, _, b⟩ := joinPi r c
    exact .next u (ih (.red b))

theorem stop (h : ¬ ToPi T) : ¬ Risk n T := by
  intro w
  cases w with
  | product r | bound r | next r => exact h ⟨_, _, r⟩

theorem skip (d : ¬ ToPi A) (v : ∀ i, Red A (var i) → n ≤ i)
    (e : ¬ Risk (n+1) E) : ¬ Risk n (pi A E) := by
  intro w
  cases w with
  | product r q =>
    obtain ⟨_, _, eq, l, _⟩ := r.pi_inv
    cases eq
    exact d (toPiOfConv (.red l) q)
  | bound r q i =>
    obtain ⟨_, _, eq, l, _⟩ := r.pi_inv
    cases eq
    exact Nat.not_lt_of_le (v _ (l.trans q)) i
  | next r q =>
    obtain ⟨_, _, eq, _, l⟩ := r.pi_inv
    cases eq
    exact e (change q (.symm (.red l)))

theorem agree (k : Tight I) (c : Conv T W) (no : ¬ Risk 0 W) :
    I.hi ⟨Γ,m,T⟩ ↔ I.lo ⟨Γ,m,T⟩ :=
  ⟨fun h => Classical.byContradiction fun b => no (change (tight k ⟨h,b⟩) c), fun h => I.sub h⟩

/-- No typing of the displayed product is needed. Only the triple's
    actual type has to be sorted, which the upper test ensures. -/
theorem one (k : Tight I) (c : Conv T (pi A E)) (a : ¬ ToPi A) (b : ¬ ToPi E) :
    I.hi ⟨Γ,m,T⟩ ↔ I.lo ⟨Γ,m,T⟩ :=
  agree k c (skip a (fun _ _ => Nat.zero_le _) (stop b))

theorem returned (k : Tight I) (c : Conv T (pi (sort t) (var 0))) :
    I.hi ⟨Γ,m,T⟩ ↔ I.lo ⟨Γ,m,T⟩ := by
  apply one k c _ (variableNotPi 0)
  rintro ⟨_, _, r⟩
  cases r.fromSort

/-- A weakened domain cannot become one of the n newly bound variables. -/
theorem outer (h : ¬ ToPi A) (e : ¬ Risk (n+1) E) :
    ¬ Risk n (pi (A.ren (fun i => n + i)) E) := by
  let restore := fun i => (var (i - n) : Tm S)
  have back : (A.ren (fun i => n + i)).sub restore = A := by
    rw [sub_ren]
    simp only [restore, Nat.add_sub_cancel_left, sub_id]
  apply skip _ _ e
  · rintro ⟨_, _, r⟩
    have w := r.sub restore
    rw [back, sub] at w
    exact h ⟨_, _, w⟩
  · intro i r
    obtain ⟨j, q⟩ := Parallel.count r
    have eq := variableOnly (Delay.bound q)
    have move (k : Nat) (a : Tm S) :
        Delay.advance k (a.ren (fun i => n + i)) =
          (Delay.advance k a).ren (fun i => n + i) := by
      induction k generalizing a with
      | zero => rfl
      | succ _ ih => rw [Delay.advance, Development.renames, ih]; rfl
    rw [move] at eq
    cases w : Delay.advance j A with
    | var b =>
      rw [w, ren] at eq
      cases eq
      exact Nat.le_add_right n b
    | _ => rw [w] at eq; cases eq

/-- Arbitrarily many independent nonproduct arguments before a return.
    Domains are given in the outer context and shifted past the prefix. -/
def series (n : Nat) (i : Nat) : List (Tm S) → Tm S
  | [] => var i
  | A :: rest => pi (A.ren (fun j => n + j)) (series (n+1) (i+1) rest)

theorem independent (k : Tight I) {args : List (Tm S)} (c : Conv T (pi (sort t) (series 1 0 args)))
    (h : ∀ A ∈ args, ¬ ToPi A) : I.hi ⟨Γ,m,T⟩ ↔ I.lo ⟨Γ,m,T⟩ := by
  have aux (n i : Nat) : ¬ Risk n (series n i args) := by
    clear c
    induction args generalizing n i with
    | nil => exact stop (variableNotPi i)
    | cons a rest ih =>
      exact outer (h a (.head _)) (ih (fun A z => h A (.tail _ z)) _ _)
  apply agree k c
  apply skip _ (fun _ _ => Nat.zero_le _) (aux 1 0)
  rintro ⟨_, _, r⟩
  cases r.fromSort

end FrontierResearch.FreshDomain
