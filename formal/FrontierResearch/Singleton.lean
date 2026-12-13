import FrontierResearch.ExtraArgument.Fixed.Palette

/-! Closing a dependent prefix while preserving a demand for the old sort q.
    The two new sorts distinguish a declaration that can be formed from one
    that supplies the required codomain. -/
namespace FrontierResearch.OneEntry
open Tm Regular ExtraArgument.Fixed
open Guard (changeSort)
open PairWitness (up)

inductive Label where
  | old (p : S)
  | a
  | b

open Label
inductive Ax : Label → Label → Prop where
  | keep {s t} : Θ.ax s t → Ax (old s) (old t)
  | first : Ax a a
  | second : Ax b b

inductive Rule : Label → Label → Label → Prop where
  | keep {s t p} : Θ.rule s t p → Rule (old s) (old t) (old p)
  | left {p} : Rule (old p) a a
  | right {p} : Rule (old p) b b
  | loose : Rule a (old e) a
  | strict : Rule a (old q) b
  | outer : Rule a b a
  | inner : Rule b b b

def P : Spec Label := ⟨Ax,Rule⟩
abbrev Term := Tm Label
abbrev put := changeSort old
abbrev env (Γ : List T) := Γ.map put

variable {Γ : List T} {U V A : T} {X Y M : Term} {i : S} {p : Label}

theorem embed (h : R Θ Γ U V) : R P (env Γ) (put U) (put V) :=
  FiniteTable.translate old Ax.keep Rule.keep h

/- Collapsing a and b to one fresh sort loses demand information.
   Use it only to prove conservativity on old subjects. -/
private def erase : Label → Option S
  | old s => some s
  | a | b => none

private theorem round (U : T) : changeSort erase (put U) = Guard.up U := by
  induction U <;> simp_all [put, Guard.up, changeSort, erase]

private theorem reflectOld (r : Red (put U) X) (h : R P (env Γ) X (sort p)) :
    ∃ t Z, p = old t ∧ Red U Z ∧ R Θ Γ Z (sort t) := by
  have d : R (Guard.extendBy Θ (fun _ => True) (fun _ => True))
      ((env Γ).map (changeSort erase)) (changeSort erase X) (sort (erase p)) := by
    apply FiniteTable.translate (P := P) (A := sort p) erase _ _ h
    · intro _ _ j
      cases j <;> first | assumption | trivial
    · intro _ _ _ j
      cases j <;> first | assumption | trivial
  have c : changeSort erase ∘ put = Guard.up := funext round
  rw [env, List.map_map, c] at d
  have g : Guard.Old (Γ.map Guard.up) := by
    intro w l
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp l
    exact Guard.cleanUp _
  have m := Guard.reduces erase r
  rw [round] at m
  obtain ⟨k,y⟩ := Guard.reflectExtension e d g (Guard.cleanRed m (Guard.cleanUp U))
  have w : Guard.back e ∘ Guard.up = id := funext (Guard.backUp e)
  rw [List.map_map, w, List.map_id] at y
  have l := Guard.reduces (fun z : Option S => z.getD e) m
  change Red (Guard.back e (Guard.up U)) _ at l
  rw [Guard.backUp] at l
  cases p with
  | old t => exact ⟨t,_,rfl,l,y⟩
  | a | b => exact (k rfl).elim

/-- The original declaration can supply its reduct at the very same index. -/
theorem restore {Δ : List Term} {W : Term} (v : R P Δ X (sort p))
    (r : Red X Y) (h : R P (Y :: Δ) M W) : R P (X :: Δ) M W := by
  have f : MapTo P .only (Y :: Δ) (X :: Δ) var := by
    refine ⟨(valid v).extend v, ?_⟩
    intro _ _ l
    rw [sub_id]
    cases l with
    | zero => exact .reduce rfl (.start v) (r.ren Nat.succ)
    | succ l => exact .wk ((valid v).vars l) v
  simpa only [sub_id] using transport h f

def bind : List T → Term → Term
  | [], m => m
  | A :: Γ, m => bind Γ (pi (put A) m)

def wrap (U : T) := pi (sort a) (up (put U))
def pack (Γ : List T) (U : T) := bind Γ (wrap U)

private theorem close (g : Valid Θ .only Γ) (h : R P (env Γ) M (sort p))
    (z : ∀ i, Rule (old i) p p) : R P [] (bind Γ M) (sort p) := by
  induction Γ generalizing M with
  | nil => exact h
  | cons A Γ ih =>
    obtain ⟨i,v⟩ := ProductHead.previous (g.vars .zero)
    exact ih (M := pi (put A) M) (valid v) (.prod (embed v) h (z i))

theorem loose (u : R Θ Γ U (sort e)) : R P [] (pack Γ U) (sort a) := by
  have w := embed u
  have x : R P (env Γ) (sort a) (sort a) := (valid w).sorts Ax.first
  exact close (M := wrap U) (valid u) (.prod x (.wk w x) Rule.loose) (fun _ => .left)

theorem strict (v : R Θ Γ V (sort q)) : R P [] (pack Γ V) (sort b) := by
  have w := embed v
  have x : R P (env Γ) (sort a) (sort a) := (valid w).sorts Ax.first
  exact close (M := wrap V) (valid v) (.prod x (.wk w x) Rule.strict) (fun _ => .right)

/-- A reduct may have changed every binder. Restore them oldest first.
    An old domain cannot switch to a new sort to bypass the right rule. -/
theorem unbind (g : Valid Θ .only Γ) (r : Red (bind Γ M) X) (d : R P [] X (sort b)) :
    ∃ Y, Red M Y ∧ R P (env Γ) Y (sort b) := by
  induction Γ generalizing M with
  | nil => exact ⟨_,r,d⟩
  | cons A Γ ih =>
    obtain ⟨i,v⟩ := ProductHead.previous (g.vars .zero)
    obtain ⟨_,l,y⟩ := ih (M := pi (put A) M) (valid v) r
    obtain ⟨_,_,rfl,rx,ry⟩ := l.pi_inv
    obtain ⟨_,_,f,h,k⟩ := Pair.form y
    obtain ⟨_,_,rfl,_⟩ := reflectOld rx f
    cases k
    exact ⟨_,ry,restore (p := old i) (embed v) rx h⟩

/-- A successful strict sorting of any reduct transfers to the original Θ. -/
theorem unpack (g : Valid Θ .only Γ) (r : Red (pack Γ U) X) (d : R P [] X (sort b)) :
    ∃ Y, Red U Y ∧ R Θ Γ Y (sort q) := by
  obtain ⟨_,l,y⟩ := unbind (M := wrap U) g r d
  obtain ⟨_,_,rfl,rx,ry⟩ := l.pi_inv
  rw [rx.fromSort] at y
  obtain ⟨_,_,f,h,k⟩ := Pair.form y
  cases Uniqueness.view (Subject.sound f) with
  | ax ax c =>
    cases Uniqueness.sortEq c
    cases ax
    cases k
    have v := Thin.drop (valid f) h ry
    have m := ry.ren Nat.pred
    unfold up at m
    rw [Thin.lower] at m
    obtain ⟨_,Z,j,w,t⟩ := reflectOld (p := old q) m v
    cases j
    exact ⟨Z,w,t⟩

end FrontierResearch.OneEntry
