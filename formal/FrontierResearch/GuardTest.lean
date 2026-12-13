import FrontierResearch.Guard

namespace FrontierResearch.GuardTest
open Tm Regular Guard
universe u
variable {S : Type u} {P : Spec S} {p q : S}
  {Γ : List (Tm S)} {b T L : Tm S}
  {Δ : List (Tm (Option S))} {U V A a C : Tm (Option S)}

abbrev dot : Tm (Option S) := sort none
abbrev sh (m : Tm (Option S)) := m.ren Nat.succ
def H (V : Tm (Option S)) := pi (pi dot (sh V)) dot

private theorem shiftH (V : Tm (Option S)) : sh (H V) = H (sh V) := by
  simp only [H, dot, sh, ren, ren_ren]
  rfl

def Pulled (P : Spec S) (q : S) (Δ : List (Tm (Option S))) (U : Tm (Option S)) :=
  ∃ E r, Red U E ∧ R (spec P q) Δ E (sort r) ∧ (r = none ∨ r = some q)

theorem Pulled.pop (w : Pulled P q (A :: Δ) (sh U)) (h : R (spec P q) Δ a A) :
    Pulled P q Δ U := by
  obtain ⟨E, r, d, k, e⟩ := w
  have t : Red ((sh U).inst a) (E.inst a) := d.sub (single a)
  rw [inst_ren_succ] at t
  exact ⟨_, r, t, instantiate k h, e⟩

private theorem gate {r t : Option S} (ru : (spec P q).rule none r t) :
    r = none ∨ r = some q := by
  cases r with
  | none => exact .inl rfl
  | some r =>
    cases t with
    | none => exact .inr (congrArg some ru)
    | some => cases ru

/-- In the context x:U, h:H(V), ... (newest first), typing λz:•.x
    forces a sorted reduct of U at one of just two sorts. -/
theorem inspect (x : Lookup Δ 0 U)
    (k : R (spec P q) Δ (lam dot (var 1)) C) : Pulled P q Δ U := by
  obtain ⟨_, _, _, f, w⟩ := Repair.generation k
  have d := Pair.varInv f (.succ x)
  obtain ⟨t, _, a, y, r⟩ := Pair.form w
  have z : R (spec P q) Δ dot dot := (valid k).sorts trivial
  suffices Pulled P q (dot :: Δ) (sh U) from this.pop z
  cases Uniqueness.view (Subject.sound a) with
  | ax rule c =>
    cases Uniqueness.sortEq c
    cases t with
    | none => exact ⟨_, _, d, y, gate r⟩
    | some => cases rule

def tag (i : Nat) : Tm (Option S) := app (var i) (lam dot (var 1))
def g (V : Tm (Option S)) := lam V (lam (tag 2) dot)

private theorem rigid (d : Red (tag 1) A) : A = tag 1 := by
  apply d.preserve (Q := fun t => t = tag 1) _ rfl
  rintro _ _ rfl w
  cases w with
  | app f a =>
    cases f
    cases a with
    | lam x y => cases x; cases y; rfl

/-- The two lambda annotations survive any choices of types and
    trailing reductions. Only the second one is needed. -/
theorem extract {s : Option S} (x : Lookup Δ 0 U)
    (k : R (spec P q) Δ (app (g V) (var 0)) C)
    (w : R (spec P q) Δ C (sort s)) : Pulled P q Δ U := by
  obtain ⟨D, E, f, _, tail⟩ := Pair.appInv k
  obtain ⟨_, _, d, body, _⟩ := Repair.generation f
  obtain ⟨_, _, e, _, _⟩ := Repair.generation body
  obtain ⟨_, _, eq, _, r⟩ := d.pi_inv
  cases eq
  have p := ((e.trans r).sub (single (var 0))).trans tail
  change Red (pi (tag 1) _) _ at p
  obtain ⟨_, _, rfl, a, _⟩ := p.pi_inv
  cases rigid a
  obtain ⟨_, y⟩ := domain w
  obtain ⟨_, _, _, z, _⟩ := Pair.appInv y
  exact inspect x z

private theorem prepare (v : R (spec P q) Δ V (sort (some q))) :
    R (spec P q) Δ (H V) dot ∧ R (spec P q) Δ (lam (pi dot (sh V)) dot) (H V) := by
  have z : R (spec P q) Δ dot dot := (valid v).sorts trivial
  have l : R (spec P q) Δ (pi dot (sh V)) dot := .prod z (.wk v z) rfl
  have w : R (spec P q) Δ (H V) dot := .prod l (.wk z l) trivial
  exact ⟨w, .abs (.wk z l) w⟩

theorem force (test : Pair.Test (spec P q))
    (v : R (spec P q) Δ V (sort (some q))) (u : R (spec P q) Δ U (sort (some p)))
    (x : Lookup Δ 0 U) (h : R (spec P q) Δ (var 1) (H V)) (c : Conv V U) :
    Pulled P q Δ U := by
  have z : R (spec P q) (V :: Δ) dot dot := (valid v).extend v |>.sorts trivial
  have h' : R (spec P q) (V :: Δ) (var 2) (sh (H V)) := .wk h v
  rw [shiftH] at h'
  have l : R (spec P q) (V :: Δ) (lam dot (var 1)) (pi dot (sh (sh V))) :=
    .abs (.wk (.start v) z) (.prod (s := none) (t := some q) (u := none)
      z (.wk (.wk v v) z) rfl)
  have a : R (spec P q) (V :: Δ) (tag 2) dot := .app h' l
  have b : R (spec P q) (V :: Δ) (pi (tag 2) dot) dot := .prod a (.wk z a) trivial
  have w : R (spec P q) Δ (pi V (pi (tag 2) dot)) dot := .prod v b rfl
  have f : R (spec P q) Δ (g V) (pi V (pi (tag 2) dot)) :=
    .abs (.abs (.wk z a) b) w
  obtain ⟨_, _, y, d, _⟩ :=
    Pair.application test w u f ((valid u).vars x) (.red .refl) c
  exact extract x y d

/-- First discharge x with the given inhabitant, then h with a constant.
    The auxiliary sort is impossible after returning to the old syntax. -/
theorem transfer (test : Pair.Test (spec P q)) (k : R P Γ b T)
    (u : R P Γ T (sort p)) (v : R P Γ L (sort q)) (c : Conv L T) :
    ∃ E, Red T E ∧ R P Γ E (sort q) := by
  have v' : R (spec P q) (Γ.map up) (up L) (sort (some q)) := embed q v
  have u' : R (spec P q) (Γ.map up) (up T) (sort (some p)) := embed q u
  obtain ⟨w, h⟩ := prepare v'
  have a := Has.wk u' w
  have g : R (spec P q) (sh (up T) :: H (up L) :: Γ.map up)
      (var 1) (sh (sh (H (up L)))) := .wk (.start w) a
  rw [shiftH, shiftH] at g
  have r := force test (.wk (.wk v' w) a) (.wk a a) .zero g
    (Spines.convRen (Spines.convRen (converts some c) Nat.succ) Nat.succ)
  have t := (r.pop (.wk (embed q k) w)).pop h
  obtain ⟨_, _, d, y, e⟩ := t
  obtain ⟨z, r, l⟩ := recover d y
  rcases e with e | rfl
  · exact (z e).elim
  · exact ⟨_, r, l⟩

end FrontierResearch.GuardTest
