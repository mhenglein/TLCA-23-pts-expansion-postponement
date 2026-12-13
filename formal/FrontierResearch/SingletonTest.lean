import FrontierResearch.Singleton

/-! A three-node subject in a one-entry context, a closed double
    abstraction, and a pair of closed products with the same domain. -/
namespace FrontierResearch.OneEntry
open Tm Regular ExtraArgument.Fixed Label
open HeadCall (CanType)
open Erasing (One)
open PairWitness (up hide box)
universe u

def N : Term := ExtraArgument.Early.lastArg b
def Supply (X : Term) := ∃ Z, Red X Z ∧ R P [] Z (sort b)

def Single := ∀ {X T}, R P [] X (sort a) → D P [X] N T → CanType P [X] N
def Closed := ∀ {X T}, D P [] (lam X N) T → CanType P [] (lam X N)

/-- Both sides have the same domain. Exactly one contraction on each
    side takes place in its codomain. -/
structure Square (A B C D : Term) : Prop where
  first : R P [] (pi A B) (sort a)
  second : R P [] (pi A C) (sort b)
  left : One B D
  right : One C D

def Weak := ∀ {A B C D}, Square A B C D → Supply (pi A B)
def Exact := ∀ {A B C D}, Square A B C D → R P [] (pi A D) (sort b)

variable {X Y Z A B C W : Term}

private theorem drop {Δ : List Term} {H L : Term} (v : Valid P .only Δ)
    (h : R P (H :: Δ) L (sort b)) (r : Red (up Y) L) :
    ∃ Z, Red Y Z ∧ R P Δ Z (sort b) := by
  have l := r.ren Nat.pred
  unfold up at l
  rw [Thin.lower] at l
  exact ⟨_,l,Thin.drop v h r⟩

theorem demand (x : R P [] X (sort a)) : CanType P [X] N ↔ Supply X := by
  constructor
  · rintro ⟨_,d⟩
    obtain ⟨_,_,_,f,g⟩ := Repair.generation d
    obtain ⟨_,_,j,k,w⟩ := Pair.form g
    cases Uniqueness.view (Subject.sound j) with
    | ax ax c =>
      cases Uniqueness.sortEq c
      cases ax
      cases w
      obtain ⟨_,r,h⟩ := drop (Y := up X) (valid j) k (Pair.varInv f (.succ .zero))
      exact drop (valid x) h r
  · rintro ⟨Z,l,y⟩
    have v := Has.reduce rfl (Has.start x) (l.ren Nat.succ)
    have f : R P [X] (sort b) (sort b) := (valid v).sorts Ax.second
    exact ⟨_,.abs (.wk v f) (.prod f (.wk (.wk y x) f) Rule.inner)⟩

/-- The final assignment in a proposed R derivation is unrestricted. -/
theorem ordinary (x : R P [] X (sort a)) (y : R P [] Y (sort b)) (c : Conv X Y) :
    D P [] (lam X N) (pi X (pi (sort b) (up (up Y)))) := by
  have i := Subject.sound x
  have j := Has.wk (Subject.sound y) i
  have v := Has.conv rfl (Has.start i) j (Spines.convRen c Nat.succ)
  have f : D P [X] (sort b) (sort b) := (valid v).sorts Ax.second
  have g := Has.prod f (.wk j f) Rule.inner (P := P)
  exact .abs (.abs (.wk v f) g) (.prod i g Rule.outer)

theorem Square.conv (h : Square A B C W) : Conv (pi A B) (pi A C) :=
  (Conv.red (.pi .refl h.left.red)).trans (.symm (.red (.pi .refl h.right.red)))

theorem weakOfSingle (t : Single) : Weak := by
  intro A B C W s
  cases Uniqueness.view (ordinary s.first s.second s.conv) with
  | abs f _ _ => exact (demand s.first).mp (t s.first f)

theorem weakOfClosed (t : Closed) : Weak := by
  intro A B C W s
  obtain ⟨_,h⟩ := t (ordinary s.first s.second s.conv)
  obtain ⟨_,_,_,f,_⟩ := Repair.generation h
  exact (demand s.first).mp ⟨_,f⟩

theorem weakOfExact (t : Exact) : Weak := fun s => ⟨_,.pi .refl s.left.red,t s⟩

private theorem renameStep {U V : T} (h : One U V) (ρ : Nat → Nat) :
    One (U.ren ρ) (V.ren ρ) := by
  induction h generalizing ρ with
  | beta => rw [ren_inst]; exact .beta
  | funPos _ i => exact .funPos (i _)
  | arg _ i => exact .arg (i _)
  | ann _ i => exact .ann (i _)
  | body _ i => exact .body (i _)
  | dom _ i => exact .dom (i _)
  | cod _ i => exact .cod (i _)

private theorem putStep {U V : T} (h : One U V) : One (put U) (put V) := by
  unfold put
  induction h with
  | beta => rw [Guard.instanceEq]; exact .beta
  | funPos _ i => exact .funPos i
  | arg _ i => exact .arg i
  | ann _ i => exact .ann i
  | body _ i => exact .body i
  | dom _ i => exact .dom i
  | cod _ i => exact .cod i

private theorem inside {A' : Term} (Γ : List T) (l : One X Z) (r : One Y Z) :
    ∃ A B C W, bind Γ (pi A' X) = pi A B ∧ bind Γ (pi A' Y) = pi A C ∧
      One B W ∧ One C W := by
  induction Γ generalizing X Y Z A' with
  | nil => exact ⟨_,_,_,_,rfl,rfl,l,r⟩
  | cons D Γ ih => exact ih (A' := put D) (.cod l) (.cod r)

theorem shifted {U V : T} (j : One U V) : One (up (put U)) (up (put V)) := by
  have k := putStep (renameStep j Nat.succ)
  unfold put at *
  rw [Guard.renames, Guard.renames] at k
  exact k

theorem packSteps {U V L : T} (Γ : List T) (l : One U L) (r : One V L) :
    ∃ A B C W, pack Γ U = pi A B ∧ pack Γ V = pi A C ∧ One B W ∧ One C W := by
  exact inside (A' := sort a) Γ (shifted l) (shifted r)

/-- Close the two sides of the old fork together. Recover the very
    same q request in the original, possibly dependent, context. -/
theorem sufficient (t : Weak) : PairWitness.Test Θ e q r := by
  intro Γ A m x I v u j
  have l : One (hide e A m x) (box e (m.inst x)) := by
    rw [← PairWitness.openBox]
    exact .beta
  have k : One (box e I) (box e (m.inst x)) := .cod (renameStep j Nat.succ)
  obtain ⟨D,B,C,W,f,g,i,n⟩ := packSteps Γ l k
  have a₁ := loose u
  have b₁ := strict v
  rw [f] at a₁
  rw [g] at b₁
  obtain ⟨_,p,z⟩ := t (A := D) (B := B) (C := C) (D := W) ⟨a₁,b₁,i,n⟩
  rw [← f] at p
  exact (PairWitness.exactTest gate v u (PairWitness.join e A j.red)).mpr (unpack (valid u) p z)

private theorem necessary (ep : ∀ (I : Type u) (Q : Spec I), EP Q) : Exact := by
  intro A B C W s
  have d := Subject.reduction (Subject.sound s.second) (.pi .refl s.right.red)
  have z := HeadCall.universal.{0}.mpr (HeadCall.universal.mp ep)
  exact Repair.exactSort (Repair.drop (z _ _ _ _ _ d))

theorem weakCriterion : (∀ (I : Type u) (Q : Spec I), EP Q) ↔ Weak :=
  ⟨fun ep => weakOfExact (necessary ep),fun t => PairWitness.fixed.mpr (sufficient t)⟩

theorem exactCriterion : (∀ (I : Type u) (Q : Spec I), EP Q) ↔ Exact :=
  ⟨necessary,fun t => weakCriterion.mpr (weakOfExact t)⟩

theorem singleCriterion : (∀ (I : Type u) (Q : Spec I), EP Q) ↔ Single := by
  refine ⟨?_,fun t => weakCriterion.mpr (weakOfSingle t)⟩
  intro ep X T _ d
  have z := HeadCall.universal.{0}.mpr (HeadCall.universal.mp ep)
  obtain ⟨_,_,v⟩ := Repair.drop (z _ _ _ _ _ d)
  exact ⟨_,v⟩

theorem closedCriterion : (∀ (I : Type u) (Q : Spec I), EP Q) ↔ Closed := by
  refine ⟨?_,fun t => weakCriterion.mpr (weakOfClosed t)⟩
  intro ep X T d
  have z := HeadCall.universal.{0}.mpr (HeadCall.universal.mp ep)
  obtain ⟨_,_,v⟩ := Repair.drop (z _ _ _ _ _ d)
  exact ⟨_,v⟩

end FrontierResearch.OneEntry
