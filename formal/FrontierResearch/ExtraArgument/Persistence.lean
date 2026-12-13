import FrontierResearch.ExtraArgument.Visits

namespace FrontierResearch.ExtraArgument
open Tm Regular Saturation TwinStream Uniqueness
open Loop (Term s)
open Delay (P)
variable {j : Nat} {a b f X Y L V m t : Term}

private theorem fixed (d : Red (var j) t) : t = var j :=
  d.preserve (Q := fun z => z = var j) (by rintro _ _ rfl g; cases g; rfl) rfl

private theorem stuck (h : AtHead j f) (d : Red (app f a) t) :
    ∃ g b, t = app g b ∧ Red f g ∧ Red a b := by
  obtain ⟨g, b, r, u, e | ⟨_, _, rfl, _⟩⟩ := Root.fromApp d
  · exact ⟨g, b, e, r, u⟩
  · cases h.red r

/-- In the y context, no weakening of an older term is even
    convertible to this first argument. The last argument of b stays y. -/
theorem usesY (L X V : Term) : ¬ Conv (code L X) (shift1 V) := by
  intro d
  let ρ : Nat → Nat := fun i => if i = 0 then 1 else i
  have e : (shift1 V).ren ρ = shift1 V := by
    unfold shift1
    rw [ren_ren]
    rfl
  have h := Spines.convRen d ρ
  rw [e] at h
  obtain ⟨_, g, z⟩ := (d.trans h.symm).join
  obtain ⟨_, _, rfl, _, r⟩ := Root.fromLam g
  obtain ⟨_, _, eq, _, w⟩ := Root.fromLam z
  cases eq
  obtain ⟨_, _, rfl, _, l⟩ := stuck (.app (.app .var)) r
  obtain ⟨_, _, eq, _, n⟩ := stuck (.app (.app .var)) w
  cases eq
  cases fixed l
  cases fixed n

theorem plainIndependent (i : Nat) :
    argument .plain (label .plain i) (W .plain (i+1)) = shift1 (W .plain (i+1)) := rfl

theorem alwaysStar (p : Case) (h : p ≠ .changing) (i : Nat) : shift1 (label p i) = s := by
  cases p <;> cases i <;> first | rfl | contradiction

private theorem labelRigid (i : Nat) {t : Term} (h : Red (shift1 (label .changing i)) t) :
    t = shift1 (label .changing i) := by
  induction i generalizing t with
  | zero => exact h.fromSort
  | succ i ih =>
    obtain ⟨_, _, rfl, a, b⟩ := h.pi_inv
    rw [ih a, b.fromSort]
    rfl

/-- All changing annotations are in distinct conversion classes. -/
theorem different {i j : Nat}
    (c : Conv (shift1 (label .changing i)) (shift1 (label .changing j))) : i = j := by
  obtain ⟨_, p, q⟩ := c.join
  have h := (labelRigid i p).symm.trans (labelRigid j q)
  clear c p q
  induction i generalizing j with
  | zero => cases j <;> first | rfl | cases h
  | succ i ih =>
    cases j with
    | zero => cases h
    | succ j => exact congrArg Nat.succ (ih (Tm.pi.inj h).1)

theorem hidden (i j : Nat) (X a L : Term) :
    ¬ Head (W .changing i) (pi X (answer j a L)) := by
  intro h
  cases HeadFrame.same (first .changing i) h rfl rfl

private theorem keep (r : Red (answer 0 a L) t) :
    ∃ b M, t = answer 0 b M ∧ Red a b ∧ Red L M := by
  obtain ⟨_, _, rfl, g, z⟩ := stuck (.app .var) r
  obtain ⟨_, _, rfl, h, u⟩ := stuck .var g
  obtain ⟨_, _, rfl, v, e⟩ := Root.fromLam z
  cases fixed h
  cases fixed e
  exact ⟨_, _, rfl, u, v⟩

/-- The shorter, single-argument relation of #62 has no move here. -/
theorem noShort (p : Case) (i j : Nat) (X L : Term) :
    ¬ Red (W p i) (pi X (app (var j) (lam L (var 1)))) := by
  intro h
  obtain ⟨_, g, z⟩ := (Conv.trans (.symm (.red h)) (.red (visits p i))).join
  obtain ⟨_, _, rfl, _, v⟩ := g.pi_inv
  obtain ⟨_, _, eq, _, w⟩ := z.pi_inv
  cases eq
  obtain ⟨_, _, rfl, r, _⟩ := stuck .var v
  cases fixed r
  obtain ⟨_, _, e, _, _⟩ := keep w
  cases e

/-- From any convertible representative, a further visit is possible.
    No rule about reduction of subjects in R enters this statement. -/
theorem persists (p : Case) (i : Nat) (d : Conv m (W p i)) :
    ∃ X a, Visit 1 a (shift1 (label p i)) X m ∧ Red (W p (i+1)) X ∧
      Red (argument p (label p i) (W p (i+1))) a := by
  obtain ⟨_, h, r⟩ := (d.trans (.red (visits p i))).join
  obtain ⟨_, _, rfl, x, u⟩ := r.pi_inv
  obtain ⟨b, M, rfl, y, z⟩ := keep u
  have e : M = shift1 (label p i) := by
    cases p with
    | changing => exact labelRigid i z
    | _ => cases i <;> exact z.fromSort
  subst M
  exact ⟨_, b, h, x, y⟩

def Move (X m : Term) := ∃ a L, Visit 1 a L X m
def Literal (X m : Term) := ∃ a, Visit 1 a s X m

theorem infinite (p : Case) (i : Nat) (h : Conv m (W p i)) : ¬ Acc Move m := by
  intro d
  induction d generalizing i with
  | intro _ _ ih =>
    obtain ⟨X, a, v, r, _⟩ := persists p i h
    exact ih X ⟨a, _, v⟩ (i+1) (.symm (.red r))

/-- *Every* domain chosen from a convertible input remains live. -/
theorem everyDomain (p : Case) (i : Nat) (h : Conv m (W p i)) {B : Term}
    (r : Red m (pi X B)) : Conv X (W p (i+1)) ∧ ¬ Acc Move X := by
  have e := (piParts (((Conv.red r).symm.trans h).trans (.red (visits p i)))).1
  exact ⟨e, infinite p (i+1) e⟩

theorem literal (p : Case) (e : p ≠ .changing) (i : Nat) (h : Conv m (W p i)) :
    ¬ Acc Literal m := by
  intro d
  induction d generalizing i with
  | intro _ _ ih =>
    obtain ⟨X, a, v, r, _⟩ := persists p i h
    rw [alwaysStar p e i] at v
    exact ih X ⟨a, v⟩ (i+1) (.symm (.red r))

theorem counterexample (p : Case) :
    [K p].length = 1 ∧ (∀ i, R P [K p] (W p i) s ∧
      Visit 1 (argument p (label p i) (W p (i+1))) (shift1 (label p i)) (W p (i+1)) (W p i)) ∧
    Final P [K p] (W p 0) s ∧ ¬ Acc Move (W p 0) :=
  ⟨rfl, fun i => ⟨allR p i, visits p i⟩, .inl (allR p 0), infinite p 0 (.red .refl)⟩

/-- A single declaration and a single literal annotation suffice even
    when the first argument cannot be moved out of the y binder. -/
theorem dependentChain :
    ∃ (Γ : List Term) (U A : Nat → Term), Γ.length = 1 ∧ ¬ Acc Literal (U 0) ∧
      ∀ i, R P Γ (U i) s ∧ Visit 1 (A i) s (U (i+1)) (U i) ∧
        ∀ V, ¬ Conv (A i) (shift1 V) := by
  refine ⟨[K .packed], W .packed, fun i => code (label .packed i) (W .packed (i+1)),
    rfl, literal .packed (by intro eq; cases eq) 0 (.red .refl), fun i => ⟨allR .packed i, ?_, usesY _ _⟩⟩
  have h := visits .packed i
  rw [alwaysStar .packed (by intro eq; cases eq)] at h
  exact h

end FrontierResearch.ExtraArgument
