import FrontierResearch.ClosedIdentity

/-! The two occurrences of X may reduce independently. Typing any reduct
    already suffices for typing the original contractum without changing X. -/
namespace FrontierResearch.OneEntry.Identity
open Tm Label Regular
open PairWitness (up)
open HeadCall (CanType Recover)
open FreshSpine (variableOnly)

variable {Γ : List Term} {X X' Z U V W : Term}

/-- An application of an identity to a variable can only return
    assignments below its own annotation, until the application disappears. -/
theorem assignment {i : Nat} (d : Lookup Γ i X') (r : Red X X')
    (p : Red (app (ident X) (var i)) W) (h : R Q Γ W V) : Red X V := by
  obtain ⟨_,_,l,k,w⟩ := Root.fromApp p
  cases variableOnly k
  obtain ⟨_,_,rfl,s,t⟩ := Root.fromLam l
  cases variableOnly t
  rcases w with rfl | ⟨_,_,e,y⟩
  · obtain ⟨_,_,f,_,m⟩ := Pair.appInv h
    obtain ⟨_,_,j,v,_⟩ := Repair.generation f
    obtain ⟨_,_,eq,_,z⟩ := j.pi_inv
    cases eq
    have a := ((Pair.varInv v .zero).trans z).sub (single (var i))
    have p := a.trans m
    change Red ((ren Nat.succ _).inst (var i)) V at p
    rw [inst_ren_succ] at p
    exact s.trans p
  · cases e
    cases variableOnly (i := i) y
    exact r.trans (Pair.varInv h d)

theorem strip {A : Term} (v : Valid Q .only Γ)
    (d : R Q (A :: Γ) V (sort b)) (l : Red (up X) V) :
    ∃ Z, Red X Z ∧ R Q Γ Z (sort b) := by
  have k := l.ren Nat.pred
  unfold up at k
  rw [Thin.lower] at k
  exact ⟨_,k,Thin.drop v d l⟩

/-- No typing assumption on either initial annotation. -/
theorem extract (h : Recover Q [] (after X)) : Answer X := by
  obtain ⟨_,l,_,m⟩ := h
  obtain ⟨_,_,rfl,r,t⟩ := Root.fromLam l
  obtain ⟨_,_,rfl,j,k⟩ := Root.fromLam t
  cases j.fromSort
  obtain ⟨_,_,_,g,_⟩ := Repair.generation m
  obtain ⟨_,_,_,u,f⟩ := Repair.generation g
  have p := assignment (.succ .zero) ((r.ren Nat.succ).ren Nat.succ) k u
  obtain ⟨_,_,c,w,z⟩ := Pair.form f
  cases Uniqueness.view (Subject.sound c) with
  | ax ax q =>
    cases Uniqueness.sortEq q
    cases ax
    cases z
    rename_i v
    cases v
    obtain ⟨_,d,e⟩ := strip (X := up X) (valid c) w p
    exact strip (valid m) e d

theorem restore (x : R Q [] X (sort a)) (z : Answer X) :
    CanType Q [] (after X) := by
  obtain ⟨Z,p,y⟩ := z
  have c : R Q [X] (sort b) (sort b) := (valid (Has.start x)).sorts Ax.second
  have v := Has.wk (Has.start x) c
  have f := identity (Has.wk (Has.wk x x) c)
  have m := Has.reduce rfl (applyArrow f v) ((p.ren Nat.succ).ren Nat.succ)
  have g := Has.prod (P := Q) c (.wk (.wk y x) c) (Rules.keep Rule.inner)
  exact ⟨_,.abs (.abs m g) (.prod x g (Rules.keep Rule.outer))⟩

theorem pointwise (x : R Q [] X (sort a)) :
    Recover Q [] (after X) ↔ Answer X :=
  ⟨extract, fun z => ⟨_,.refl,restore x z⟩⟩

theorem exact (x : R Q [] X (sort a)) :
    Recover Q [] (after X) ↔ CanType Q [] (after X) :=
  ⟨fun h => restore x (extract h), fun t => ⟨_,.refl,t⟩⟩

end FrontierResearch.OneEntry.Identity
