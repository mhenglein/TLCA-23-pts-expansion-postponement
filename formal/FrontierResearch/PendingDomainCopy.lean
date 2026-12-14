import FrontierResearch.PendingDomainCount

namespace FrontierResearch.PendingDomain
open Tm Regular
open InteriorSupply (ann)
open ResidualCall (Source Site)
open RigidPrefix (Fixes Accept Covered charge lower)
universe u
variable {S : Type u} {P : Spec S} {s t : S} {A : Tm S} {u a b f g h m n w x y z : Tm S}
  {σ : Nat → Tm S} {i j k l : Nat} {H : Source S}

def Budget (P : Spec S) (l : Nat) (σ : Nat → Tm S) (i j : Nat) :=
  ∀ n, count P l (σ n) ≤ if n = i then j else 0

theorem Budget.up (h : Budget P l σ i j) : Budget P (l+1) (lift σ) (i+1) j := by
  intro n
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    apply Nat.le_trans (shift P l (σ n))
    simpa only [Nat.succ.injEq] using h n

theorem Budget.plug (P : Spec S) (l : Nat) (a : Tm S) :
    Budget P l (single a) 0 (count P l a) := by
  intro n
  cases n with
  | zero => exact Nat.le_refl _
  | succ => exact Nat.zero_le _

theorem substitute (f : Fixes k l σ) (g : Budget P l σ i j) (m : Tm S) :
    count P l (m.sub σ) ≤ count P k m + uses i m * j := by
  induction m generalizing k l σ i with
  | var n =>
    rw [sub, count, uses]
    have x := g n
    by_cases t : n = i <;> simpa [t] using x
  | sort => simp [sub, count, uses]
  | app _ _ a b =>
    have x := a f g
    have y := b f g
    rw [sub, count, count, uses, Nat.add_mul]
    omega
  | pi _ _ a b =>
    have x := a f g
    have y := b f.up g.up
    rw [sub, count, count, uses, Nat.add_mul]
    omega
  | lam A _ a b =>
    have x := a f g
    have y := b f.up g.up
    have z : charge P l (A.sub σ) ≤ charge P k A := lower fun w => w.move f
    rw [sub, count, count, uses, Nat.add_mul]
    omega

theorem copies (h : count P k (app (lam A b) a) < count P k (b.inst a)) :
    2 ≤ uses 0 b ∧ ¬ Covered P k a := by
  have w := substitute (.plug a) (Budget.plug P k a) b
  rw [← inst] at w
  rw [count, count] at h
  constructor
  · by_cases t : uses 0 b ≤ 1
    · have u := Nat.mul_le_mul_right (count P k a) t
      rw [Nat.one_mul] at u
      omega
    omega
  · intro t
    rw [none t, Nat.mul_zero] at w
    omega

theorem copySite (s : Site H m n) (h : count P k m < count P k n) :
    2 ≤ uses 0 H.body ∧ ¬ Covered P (k+H.ctx.length) H.arg := by
  induction s generalizing k with
  | root => exact copies h
  | fn _ i | arg _ i | dom _ i =>
    rw [count, count] at h
    exact i (by omega)
  | ann s i =>
    have g := lower (P := P) (k := k) (l := k) fun x => Accept.red x s.event.one.red
    rw [count, count] at h
    exact i (by omega)
  | body _ i | cod _ i =>
    simp only [Source.over, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    rw [← Nat.add_assoc, Nat.add_right_comm]
    rw [count, count] at h
    apply i
    omega

end FrontierResearch.PendingDomain
