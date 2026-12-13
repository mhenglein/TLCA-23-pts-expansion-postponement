import FrontierResearch.ExtraArgument.Visits

/-!
A local restriction recovers the context bound of #62. The first
argument may mention y. Its free variables in the prefix matter.
-/
namespace FrontierResearch.ExtraArgument.Bound
open Tm Regular Uniqueness Spines
open Saturation (AtHead)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {i j n : Nat}
  {a b X Y L M m T : Tm S}

/-- Move just index j in the prefix. Under the product binder y stays fixed. -/
def bump (j k : Nat) := if k = j then j+1 else k

def Safe (i : Nat) (a : Tm S) :=
  (i = 0 → Stuck a) ∧ ∀ j, j+1 ≤ i → Conv a (a.ren (under (bump j)))

private theorem dom (c : Conv X Y) (B : Tm S) : Conv (pi X B) (pi Y B) := by
  obtain ⟨_, u, v⟩ := c.join
  exact .trans (.red (.pi u .refl)) (.symm (.red (.pi v .refl)))

private theorem info (d : D P Γ m T) (h : Visit i a L X m) :
    (∃ s, D P Γ X (sort s)) ∧
    ∃ U A B J, Lookup (X :: Γ) i U ∧ Conv U (pi A B) ∧
      Conv (B.inst a) (pi (pi L ((X.ren Nat.succ).ren Nat.succ)) J) := by
  cases view (Subject.reduction d h) with
  | prod x g _ _ =>
    refine ⟨⟨_, x⟩, ?_⟩
    cases view g with
    | app k u _ =>
      cases view k with
      | app w _ p =>
        cases view w with
        | varAt l c =>
          cases view u with
          | abs y _ r =>
            cases view y with
            | varAt z e =>
              cases lookupEq z (.succ .zero)
              exact ⟨_, _, _, _, l, c, p.trans (dom (r.symm.trans (piCod _ e.symm)) _)⟩

private theorem fixed (l : Lookup Γ i T) {ρ τ : Nat → Nat}
    (h : ∀ k, i < k → ρ k = τ k) : T.ren ρ = T.ren τ := by
  induction l generalizing ρ τ with
  | zero =>
    rw [ren_ren, ren_ren]
    exact congrArg (ren · _) (funext fun n => h (n+1) (by omega))
  | succ _ ih =>
    rw [ren_ren, ren_ren]
    exact ih (fun n a => h (n+1) (by omega))

private theorem index (l : Lookup Γ i T) : i < Γ.length := by
  induction l with
  | zero => simp
  | succ _ ih => simp [ih]

private theorem shift (X : Tm S) (ρ : Nat → Nat) :
    (X.ren Nat.succ).ren (under ρ) = (X.ren ρ).ren Nat.succ := by
  rw [ren_ren, ren_ren]
  rfl

private theorem lower (X : Tm S) : (X.ren Nat.succ).ren Nat.pred = X := by
  rw [ren_ren]
  exact renId X

private theorem uniqueHead {f : Tm S} (x : AtHead i f) (y : AtHead j f) : i = j := by
  induction x with
  | var => cases y; rfl
  | app _ ih => cases y with | app k => exact ih k

/-- If the next external head is not older, moving that very head must
    change the conversion class of the first argument. -/
theorem carries (d : D P Γ m T) (h : Visit i a L X m) (z : Visit (j+1) b M Y X)
    (young : j+1 ≤ i) : ¬ Conv a (a.ren (under (bump j))) := by
  intro eq
  obtain ⟨U, A, B, J, l, c, p⟩ := (info d h).2
  let ρ := under (bump j)
  have e := fixed l (ρ := ρ) (τ := id) (by
    rintro (_|k) t
    · omega
    · simp [ρ, under, bump, show k ≠ j by omega])
  rw [renId] at e
  have r := convRen c ρ
  rw [e] at r
  have k := (piParts (c.symm.trans r)).2
  have w : Conv (B.inst a) ((B.inst a).ren ρ) := by
    rw [ren_inst]
    obtain ⟨_, u, v⟩ := eq.join
    exact (convSub k (single a)).trans
      (.trans (.red (Root.arg _ u)) (.symm (.red (Root.arg _ v))))
  have t := (piParts (piParts (p.symm.trans (w.trans (convRen p ρ)))).1).2
  change Conv _ (((X.ren Nat.succ).ren Nat.succ).ren (under (under (bump j)))) at t
  rw [shift, shift] at t
  have q := convRen (convRen t Nat.pred) Nat.pred
  rw [lower, lower, lower, lower] at q
  obtain ⟨_, u, v⟩ := (piParts (((Conv.red z).symm.trans q).trans (.red (Red.ren z (bump j))))).2.join
  have impossible : j+1 = bump j j + 1 :=
    uniqueHead (AtHead.red (.app (.app .var)) u) (AtHead.red (.app (.app .var)) v)
  simp [bump] at impossible

private theorem noProduct {u v A B : Tm S} (h : Stuck a)
    (c : Conv (app (app a u) v) (pi A B)) : False := by
  obtain ⟨_, p, q⟩ := c.join
  obtain ⟨_, _, rfl, _, _⟩ := q.pi_inv
  obtain ⟨_, _, g, _, e | ⟨_, _, rfl, _⟩⟩ := Root.fromApp p
  · cases e
  obtain ⟨_, _, t, _, e | ⟨_, _, rfl, _⟩⟩ := Root.fromApp g
  · cases e
  exact h t

/-- After a self head, the only possible next head is again self and
    the earlier first argument must be able to become a lambda. -/
theorem self (d : D P Γ m T) (h : Visit 0 a L X m) (z : Visit j b M Y X) :
    j = 0 ∧ ¬ Stuck a := by
  obtain ⟨_, _, _, _, l, c, p⟩ := (info d h).2
  cases l
  have w := (piParts ((Conv.red (Red.ren z Nat.succ)).symm.trans c)).2
  have e := (convSub w (single a)).trans p
  cases j with
  | zero => exact ⟨rfl, fun k => noProduct (a := a) k e⟩
  | succ j =>
    exfalso
    apply noProduct (a := var (j+1)) _ e
    intro A B g
    cases AtHead.red .var g

def Chain (U A L : Nat → Tm S) (head : Nat → Nat) (n : Nat) :=
  ∀ i, i < n → Visit (head i) (A i) (L i) (U (i+1)) (U i) ∧ Safe (head i) (A i)

variable {U A An : Nat → Tm S} {head : Nat → Nat}

private theorem room (d : D P Γ (U 0) T) (h : Chain U A An head n) (long : 2 ≤ n) :
    0 < head 0 ∧ n + head 0 ≤ Γ.length + 2 := by
  induction n generalizing U A An head T with
  | zero => omega
  | succ n ih =>
    obtain ⟨a, g⟩ := h 0 (by omega)
    have b := (h 1 (by omega)).1
    obtain ⟨⟨_, x⟩, _, _, _, _, l, _, _⟩ := info d a
    have size := index l
    simp only [List.length_cons] at size
    have pos : 0 < head 0 := by
      cases eq : head 0 with
      | zero =>
        rw [eq] at a
        exact ((self d a b).2 (g.1 eq)).elim
      | succ => omega
    refine ⟨pos, ?_⟩
    by_cases large : 2 ≤ n
    · have t : Chain (U ∘ Nat.succ) (A ∘ Nat.succ) (An ∘ Nat.succ) (head ∘ Nat.succ) n :=
        fun i hi => h (i+1) (by omega)
      obtain ⟨p, q⟩ := ih x t large
      change 0 < head 1 at p
      change n + head 1 ≤ Γ.length + 2 at q
      cases eq : head 1 with
      | zero => omega
      | succ j =>
        rw [eq] at b
        have r : ¬ j+1 ≤ head 0 := fun k => carries d a b k (g.2 j k)
        omega
    · omega

/-- Full reductions, any PTS, varying annotations and possibly dependent a. -/
theorem bound (d : D P Γ (U 0) T) (h : Chain U A An head n) : n ≤ Γ.length + 1 := by
  by_cases long : 2 ≤ n
  · obtain ⟨p,q⟩ := room d h long
    omega
  · omega

theorem boundY (d : D P Γ (U 0) T)
    (h : ∀ i, i < n → Visit (head i) (var 0) (An i) (U (i+1)) (U i)) :
    n ≤ Γ.length + 1 := by
  apply bound (A := fun _ => var 0) (An := An) (head := head) d
  intro i hi
  refine ⟨h i hi, ?_, fun _ _ => .red .refl⟩
  intro _ _ _ u
  cases AtHead.red .var u

end FrontierResearch.ExtraArgument.Bound
