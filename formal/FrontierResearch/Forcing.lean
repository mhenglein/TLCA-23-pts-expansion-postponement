import FrontierResearch.Descent

namespace FrontierResearch.Forcing
open Tm Regular Delay Descent

variable {Γ : List Term} {W X Y A B C Z e b m T : Term} {j k : Nat}

/-- The body uses h:W either directly or via an identity. The
    identity annotation and the declaration can reduce separately. -/
inductive Head (k : Nat) (W : Term) : Term → Prop
  | here : Deep k W → Head k W (.var 0)
  | wrapped {Y : Term} : Deep k Y → Head k W (.app (.lam Y (.var 0)) (.var 0))

private theorem fixed {i} (d : Red (var i) m) : m = var i := by
  apply d.preserve (Q := fun z => z = var i) _ rfl
  rintro _ _ rfl p
  cases p; rfl

theorem head (x : Deep k W) (y : Deep k Y)
    (d : Red (app (lam Y (var 0)) (var 0)) e) : Head k W e := by
  obtain ⟨_, _, f, a, g⟩ := Root.fromApp d
  obtain ⟨_, _, rfl, r, t⟩ := Root.fromLam f
  cases fixed t
  cases fixed a
  rcases g with rfl | ⟨_, _, eq, u⟩
  · exact .wrapped (y.red r)
  · cases eq
    change Red (var 0) _ at u
    cases fixed u
    exact .here x

/-- Even the uncontracted identity cannot recover a type above its
    annotation. This rules out a potential shortcut in the R proof. -/
theorem assignment (l : Head k W e) (h : R P (W :: Γ) e T) : Deep k T := by
  cases l with
  | here x => exact (x.ren Nat.succ).red (Pair.varInv h .zero)
  | wrapped y =>
    obtain ⟨_, _, f, _, r⟩ := Pair.appInv h
    obtain ⟨_, _, p, z, _⟩ := Repair.generation f
    obtain ⟨_, _, eq, _, c⟩ := p.pi_inv
    cases eq
    have v := Pair.varInv z .zero
    exact (((y.ren Nat.succ).red (v.trans c)).sub (single (var 0))).red r

def pattern (Z X Y : Term) :=
  pi Z (app (var 0) (lam X (app (app (lam Y (var 0)) (var 0)) star)))

theorem expose (x : Deep k X) (y : Deep k Y) (d : Red (pattern Z X Y) C) :
    ∃ V U t, Head k U t ∧ C = pi V (app (var 0) (lam U (app t star))) := by
  obtain ⟨_, _, rfl, _, g⟩ := d.pi_inv
  obtain ⟨_, _, p, q, c⟩ := Root.fromApp g
  cases fixed p
  rcases c with rfl | ⟨_, _, eq, _⟩
  · obtain ⟨_, _, rfl, s, r⟩ := Root.fromLam q
    obtain ⟨_, _, a, b, l⟩ := Root.fromApp r
    have h := head (x.red s) y a
    cases b.fromSort
    rcases l with rfl | ⟨_, _, eq, _⟩
    · exact ⟨_, _, _, h, rfl⟩
    · cases h <;> cases eq
  · cases eq

theorem force (x : Deep k X) (y : Deep k Y) (d : Red (pattern Z X Y) C)
    (t : Trace j C) : k + 1 ≤ j := by
  obtain ⟨_, _, _, l, rfl⟩ := expose x y d
  cases t with
  | pi arg =>
    cases arg with
    | app abs =>
      cases abs with
      | lam body product =>
        cases product with
        | pi cod =>
          obtain ⟨_, _, f, _, r⟩ := Pair.appInv body
          exact Nat.succ_le_succ ((assignment l f).bound .refl r cod)

end FrontierResearch.Forcing
