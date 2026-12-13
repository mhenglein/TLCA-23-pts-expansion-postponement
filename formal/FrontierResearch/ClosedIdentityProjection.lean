import FrontierResearch.ClosedIdentityResidual

/-! The extra rule for the identity is not licensed by the original P.
    Check reflection again in Q, only at reducts of encoded old subjects. -/
namespace FrontierResearch.OneEntry.Identity
open Tm Label Regular ExtraArgument.Fixed
open PairWitness (up box hide)
open Guard (changeSort)

variable {Γ : List T} {U : T} {X Y Z M L : Term} {i : S} {s : Label}

private def erase : Label → Option S
  | old i => some i
  | a | b => none

private theorem cancel (U : T) : changeSort erase (put U) = Guard.up U := by
  induction U <;> simp_all [put, Guard.up, changeSort, erase]

theorem project (l : Red (put U) X) (h : R Q (env Γ) X (sort s)) :
    ∃ t V, s = old t ∧ Red U V ∧ R Θ Γ V (sort t) := by
  have d : R (Guard.extendBy Θ (fun _ => True) (fun _ => True))
      ((env Γ).map (changeSort erase)) (changeSort erase X) (sort (erase s)) := by
    apply FiniteTable.translate (P := Q) (A := sort s) erase _ _ h
    · intro _ _ j
      cases j <;> first | assumption | trivial
    · intro _ _ _ j
      cases j with
      | self => trivial
      | keep k => cases k <;> first | assumption | trivial
  have m := Guard.reduces erase l
  rw [cancel] at m
  have f : changeSort erase ∘ put = Guard.up := funext cancel
  rw [env,List.map_map,f] at d
  have g : Guard.Old (Γ.map Guard.up) := by
    intro w k
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
    exact Guard.cleanUp _
  obtain ⟨c,v⟩ := Guard.reflectExtension e d g (Guard.cleanRed m (Guard.cleanUp U))
  have k : Guard.back e ∘ Guard.up = id := funext (Guard.backUp e)
  rw [List.map_map,k,List.map_id] at v
  have p : Red (Guard.back e (Guard.up U)) _ := Guard.reduces _ m
  rw [Guard.backUp] at p
  cases s with
  | old t => exact ⟨_,_,rfl,p,v⟩
  | a | b => exact (c rfl).elim

private theorem back {Δ : List Term} (x : R Q Δ X (sort s)) (r : Red X Y)
    (d : R Q (Y :: Δ) M L) : R Q (X :: Δ) M L := by
  have f : MapTo Q .only (Y :: Δ) (X :: Δ) var := by
    refine ⟨(valid x).extend x,?_⟩
    intro _ _ k
    rw [sub_id]
    cases k with
    | zero => exact .reduce rfl (.start x) (r.ren Nat.succ)
    | succ z => exact .wk ((valid x).vars z) x
  simpa only [sub_id] using transport d f

private theorem openBind (g : Valid Θ .only Γ) (d : Answer (bind Γ M)) :
    ∃ Y, Red M Y ∧ R Q (env Γ) Y (sort b) := by
  induction Γ generalizing M with
  | nil => exact d
  | cons A Γ ih =>
    obtain ⟨i,x⟩ := ProductHead.previous (g.vars .zero)
    obtain ⟨_,l,v⟩ := ih (M := pi (put A) M) (valid x) d
    obtain ⟨_,_,rfl,r,k⟩ := l.pi_inv
    obtain ⟨_,_,u,w,h⟩ := Pair.form v
    obtain ⟨_,_,rfl,_⟩ := project r u
    cases h
    rename_i j
    cases j
    exact ⟨_,k,back (s := old i) (extend (OneEntry.embed x)) r w⟩

theorem unpackQ (g : Valid Θ .only Γ) (d : Answer (pack Γ U)) :
    ∃ V, Red U V ∧ R Θ Γ V (sort q) := by
  obtain ⟨_,l,v⟩ := openBind (M := wrap U) g d
  obtain ⟨_,_,rfl,r,k⟩ := l.pi_inv
  rw [r.fromSort] at v
  obtain ⟨_,_,x,y,t⟩ := Pair.form v
  cases Uniqueness.view (Subject.sound x) with
  | ax a c =>
    cases Uniqueness.sortEq c
    cases a
    cases t
    rename_i j
    cases j
    have h := Thin.drop (valid x) y k
    have m := k.ren Nat.pred
    unfold up at m
    rw [Thin.lower] at m
    obtain ⟨_,V,eq,z,w⟩ := project (s := old q) m h
    cases eq
    exact ⟨V,z,w⟩

end FrontierResearch.OneEntry.Identity
