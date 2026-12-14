import FrontierResearch.PredicateUseSharp

namespace FrontierResearch.PredicateUse
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules Tel closed anywhere)
open TwinStream (Head)
open TwoActual (Six)
open PredicateBinder (PairData Failure base)
universe u
variable {S : Type u} {P : Spec S} {e p q : S} {A B L I f g b a d m n z : Tm S}
  {i j k l lo : Nat} {p₀ r y h u : Tm S}

open PrincipalSupply (WN)

def share (e : S) (p₀ : Tm S) := lam (base e) (app p₀ (var 0))

theorem shareCount (v : PairData P e p₀ I L) : uses (share e p₀) = 1 := by
  simp [share, uses, count, closedCount v.typed]

theorem shareHead (v : PairData P e p₀ I L) (f : Tm S) :
    Head (app (share e p₀) f) (app p₀ f) := by
  refine .cons .root ?_
  rw [inst, sub, closed v.typed]
  exact .nil

theorem sharePair (r : Rules P e) (v : PairData P e p₀ I L) :
    PairData P e (share e p₀) I L := by
  have d := PredicateBinder.baseSort r
  have g := Tel.nil.valid.extend d
  have z := g.vars (SingleChange.firstVar d [])
  have x : R P [base e] (app p₀ (var 0)) (sort e) :=
    .app (B := sort e) (anywhere v.typed g) z
  exact ⟨PredicateBinder.abstract e _ x r, (shareHead v _).red.trans v.initial, v.sorted,
    (shareHead v _).trans v.exposes⟩

theorem shareOne (v : PairData P e (lam (base e) b) I L) :
    Erasing.One (share e (lam (base e) b)) (lam (base e) b) := by
  obtain ⟨_, _, _, u, _⟩ := Repair.generation v.typed
  have d : b.inst (var 0) = b := by
    have y := NormalTelescope.scope u
      (single (var 0)) var (by
        intro i h
        cases i with
        | zero => rfl
        | succ i => simp at h)
    exact y.trans (sub_id b)
  have g := Erasing.One.beta (A := base e) (b := b) (a := var 0)
  rw [d] at g
  exact .body g

theorem exposed (v : PairData P e p₀ I L) (n : NF p₀) : ∃ b, p₀ = lam (base e) b := by
  obtain ⟨A, b, h, _⟩ := inspect v.exposes
  have j := n.frozen h.red
  cases j.symm
  cases n with
  | lam x y =>
    obtain ⟨_, _, k, _⟩ := Repair.generation v.typed
    obtain ⟨_, _, q, a, _⟩ := k.pi_inv
    change pi (base e) (sort e) = _ at q
    cases q
    cases x.frozen a
    exact ⟨_, rfl⟩

theorem singleRedex (r : Rules P e) (lo : Nat) :
    ¬ Six P e lo ↔ Failure P e (fun p =>
      uses p = 1 ∧ ∃ q, p = share e q ∧ NF q ∧ uses q = 2 ∧ Erasing.One p q) := by
  constructor
  · intro h
    obtain ⟨_, _, _, d, ⟨n, m⟩, l⟩ := (twice r lo).mp h
    obtain ⟨_, rfl⟩ := exposed d n
    exact ⟨_, _, _, sharePair r d, ⟨shareCount d, _, rfl, n, m, shareOne d⟩, l⟩
  · rintro ⟨_, _, _, d, ⟨_, _, _, n, _, y⟩, l⟩
    exact (PredicateBinder.weakTests r lo).bad.mpr ⟨_, _, _, d, ⟨_, y.red, n⟩, l⟩

end FrontierResearch.PredicateUse
