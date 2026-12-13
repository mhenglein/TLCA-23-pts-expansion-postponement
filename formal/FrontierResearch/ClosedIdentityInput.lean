import FrontierResearch.ClosedIdentityTest
import FrontierResearch.OuterRules

/-! Inverting the input, with no hypotheses on the annotations.
    The written codomain Y can itself change before introduction. -/
namespace FrontierResearch.OneEntry.Identity
open Tm Label Regular SortPaths
open HeadCall (CanType Recover)
open PairWitness (up)

variable {Γ : List Term} {X Y Z V T : Term} {s t u : Label}

theorem identityType (h : R Q Γ (ident X) T) : Red (arrow X X) T := by
  obtain ⟨_,_,l,w,_⟩ := Repair.generation h
  exact (Red.pi .refl (Pair.varInv w .zero)).trans l

theorem join (h : R Q [] (call X Y) T) : Conv X Y := by
  obtain ⟨_,_,f,g,_⟩ := Pair.appInv h
  obtain ⟨_,_,l,_,_⟩ := Repair.generation f
  obtain ⟨_,_,eq,p,_⟩ := l.pi_inv
  cases eq
  have z := Uniqueness.piParts ((Conv.red (identityType g)).trans (.symm (.red p)))
  have k := Spines.convRen z.2 Nat.pred
  unfold up at k
  rwa [Thin.lower,Thin.lower] at k

theorem written (h : R Q [] (call X Y) T) : Answer Y := by
  obtain ⟨_,_,f,_,_⟩ := Pair.appInv h
  obtain ⟨_,_,_,v,_⟩ := Repair.generation f
  obtain ⟨_,_,_,u,_⟩ := Repair.generation v
  obtain ⟨_,_,_,m,d⟩ := Repair.generation u
  obtain ⟨_,_,i,_,k⟩ := Pair.appInv m
  have l := Pair.varInv i (.succ (.succ .zero))
  change Red (up (up (up (arrow X Y)))) _ at l
  rw [above,above,above] at l
  obtain ⟨_,_,eq,_,j⟩ := l.pi_inv
  cases eq
  have p := (j.sub (single (var 1))).trans k
  change Red ((up _).inst _) _ at p
  rw [up,inst_ren_succ] at p
  obtain ⟨_,_,a,w,r⟩ := Pair.form d
  cases Uniqueness.view (Subject.sound a) with
  | ax ax q =>
    cases Uniqueness.sortEq q
    cases ax
    cases r
    rename_i g
    cases g
    obtain ⟨_,s,z⟩ := strip (X := up (up Y)) (valid u) w p
    obtain ⟨_,o,t⟩ := strip (X := up Y) (valid v) z s
    exact strip (valid h) t o

theorem inputs (x : R Q [] X (sort a)) :
    (∃ Y, CanType Q [] (call X Y)) ↔ ∃ Z, R Q [] Z (sort b) ∧ Conv X Z := by
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨_,l,s⟩ := written h
    exact ⟨_,s,(join h).trans (.red l)⟩
  · rintro ⟨_,y,c⟩
    exact ⟨_,_,start x y c⟩

private theorem oldAx (h : Q.ax s t) : Outer.Old s ↔ Outer.Old t := by
  cases h <;> rfl

private theorem oldRule (h : Q.rule s t u) :
    Outer.Old u ↔ Outer.Old s ∧ Outer.Old t := by
  cases h with
  | self => simp [Outer.Old]
  | keep w => cases w <;> simp [Outer.Old]

private theorem oldJoint (h : Joint Q s t) : Outer.Old s ↔ Outer.Old t := by
  induction h with
  | diag => rfl
  | ax a b => exact (oldAx a).symm.trans (oldAx b)
  | prod a b _ _ i j => exact (oldRule a).trans ((and_congr i j).trans (oldRule b).symm)

theorem original (h : R Q [] (call X Y) T) :
    R Q [] X (sort a) ∨ R Q [] X (sort b) := by
  obtain ⟨_,_,_,v,_⟩ := Pair.appInv h
  obtain ⟨_,_,_,_,f⟩ := Repair.generation v
  obtain ⟨p,_,x,_,_⟩ := Pair.form f
  obtain ⟨_,r,d⟩ := written h
  have k := oldJoint (joint (Subject.sound x) (Subject.sound d) ((join h).trans (.red r)))
  cases p with
  | old _ => exact ((k.mp trivial) : False).elim
  | a => exact .inl x
  | b => exact .inr x

theorem exactOnCall (h : R Q [] (call X Y) T) :
    Answer X ↔ CanType Q [] (after X) := by
  refine ⟨?_,fun v => extract ⟨_,.refl,v⟩⟩
  intro z
  rcases original h with x | x
  · exact restore x z
  · have c : R Q [X] (sort b) (sort b) := (valid (Has.start x)).sorts Ax.second
    have u := Has.wk (Has.wk x x) c
    have y : R Q [sort b,X] (ident (up (up X))) (arrow (up (up X)) (up (up X))) :=
      .abs (.start u) (.prod u (.wk u u) (Rules.keep Rule.inner))
    have m := applyArrow y (.wk (.start x) c)
    have g := Has.prod (P := Q) c u (Rules.keep Rule.inner)
    exact ⟨_, .abs (.abs m g) (.prod x g (Rules.keep Rule.inner))⟩

theorem forward (h : R Q [] (call X Y) T) (r : Red X Y) : CanType Q [] (after X) := by
  obtain ⟨_,k,d⟩ := written h
  exact (exactOnCall h).mp ⟨_,r.trans k,d⟩

end FrontierResearch.OneEntry.Identity
