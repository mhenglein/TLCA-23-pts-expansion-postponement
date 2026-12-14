import FixedRegularityFixed

namespace FrontierResearch.FixedRegularity
open Tm Regular
open ContextStep (sh)
open NormalIdentity (checker family wrap seven)
open PairWitness (box)
open SortArgument (call)
open Erasing (One)
open HeadCall (CanType)
universe u
variable {S : Type u} {P : Spec S} {e : S} {Γ : List (Tm S)}
  {I J T : Tm S} {n lo : Nat}

/-- In the iterated examples the normal assignment required in Site
    is the only R assignment, even if the normal output has a sorting. -/
def Exact (P : Spec S) (e : S) (Γ : List (Tm S)) (J : Tm S) :=
  ∀ T, R P Γ (arg e) T ↔ T = J

private theorem wkCheck (e : S) (I : Tm S) :
    sh (checker e I) = checker e (sh I) := by
  simp only [sh,checker,family,ren,ren_ren]
  rfl

theorem Site.follow (z : Site P e Γ I J) (r : ContextInput.Rules P e) :
    let Δ := extendBy e Γ (newD e I) (mid e I)
    Site P e Δ (sh (sh (mid e I))) (sh (target e)) ∧
    Exact P e Δ (sh (target e)) ∧
    (Suffix P e n Γ → Suffix P e (n+2) Δ) := by
  obtain ⟨_,w,i,v⟩ := z.typed r
  have h := Has.wk i w
  have p : R P (newD e I :: Γ) (checker e (sh (mid e I))) (sort e) := by
    rw [← wkCheck]
    exact .wk (.prod v (.wk ((valid i).sorts r.ax) v) (r.rule _)) w
  have y := (z.principal r).mpr rfl
  have d : R P (extendBy e Γ (newD e I) (mid e I)) (arg e) (sh (target e)) := .wk y p
  refine ⟨⟨.wk h p,?_,d,NormalPair.rename (NormalPair.rename (across _ _) _) _⟩,?_,?_⟩
  · rw [← wkCheck]
    exact .start p
  · intro T
    constructor
    · intro t
      obtain ⟨_,_,f,_,l⟩ := Pair.appInv t
      have a := Pair.varInv f (.succ .zero)
      have g := ((TwinStream.Head.cons (rightHead e I) .nil).ren Nat.succ).ren Nat.succ
      obtain ⟨_,_,u,_,b⟩ := (g.factor a).pi_inv
      cases u
      have u := (b.sub (Tm.single (sort e))).trans l
      exact ((fixedTerms e).2.2.2.1.ren _).frozen u
    · rintro rfl
      exact d
  · intro x
    exact .more (.more x w (right e I) (normalMeet e)) p
      (checkStep e (NormalPair.rename (across e I) _)) (checkNormal e ((normalSeven e).ren _))

theorem Site.success (z : Site P e Γ I J) (r : ContextInput.Rules P e)
    (j : R P Γ J (sort e)) : R P Γ (seven e) (sort e) := by
  have s := (valid j).sorts r.ax
  have t : R P Γ (var 0) (checker e J) := .reduce rfl z.expect (checkStep e z.step).red
  exact .app (B := sort e) t (.abs (.wk z.feed s) (.prod s (.wk j s) (r.rule _)))

theorem failedExact (r : ContextInput.Rules P e) (h : ¬ SortArgument.Small P e)
    (lo : Nat) : ∃ Γ I, Input P e lo Γ I ∧ Exact P e Γ (sh (target e)) ∧
      ¬ CanType P Γ (seven e) := by
  obtain ⟨Δ,W,A,B,y⟩ := first h
  let f : Frame S := ⟨Δ,W,A,B⟩
  have u : Failure P e _ _ _ _ := Frame.run (t := f) r y lo
  obtain ⟨z,b⟩ := u.grow r
  obtain ⟨a,t,_⟩ := z.follow (n := 0) r
  have d := ((z.next r b).grow r).2
  exact ⟨_,_,⟨a,⟨_,rfl⟩,2*(lo+1),by omega,Frame.suffix (t := f) r y (lo+1)⟩,t,d⟩

theorem readExact (z : Site P e Γ I J) (r : ContextInput.Rules P e)
    (p : Exact P e Γ J) (n : ExtraArgument.Fixed.NF J)
    (h : CanType P Γ (seven e)) : R P Γ J (sort e) := by
  obtain ⟨_,t⟩ := h
  obtain ⟨_,_,_,b,_⟩ := Pair.appInv t
  obtain ⟨_,_,_,l,c,y⟩ := ContextForce.sortedBody (m := arg e) r.ax ⟨_,.refl,_,b⟩
  have u : ExtraArgument.Fixed.NF (arg e) :=
    .app .var .sort (by intro _ _ a; cases a)
  cases u.frozen l
  cases (p _).mp c
  exact n.retype y (Subject.reduction (Subject.sound z.ty) z.step.red)

theorem Site.repeatIff (z : Site P e Γ I J) (r : ContextInput.Rules P e) :
    CanType P (extendBy e Γ (newD e I) (mid e I)) (seven e) ↔
    CanType P Γ (seven e) := by
  obtain ⟨f,g,_⟩ := z.follow (n := 0) r
  constructor
  · intro t
    have y := readExact f r g ((fixedTerms e).2.2.2.1.ren _) t
    have w := (z.typed r).2.1
    have a := Thin.drop ((valid w).extend w) y (m := target e) .refl
    rw [Thin.lower] at a
    exact ⟨_,(z.targetIff r).mp ⟨_,a⟩⟩
  · intro t
    have w := (z.typed r).2.1
    obtain ⟨_,d⟩ := ProductHead.previous (valid f.ty |>.vars .zero)
    exact ⟨_,f.success r (.wk (.wk (z.read r t) w) d)⟩

theorem Exact.miss (v : Input P e lo Γ I) (h : Exact P e Γ (sh (target e))) :
    ¬ R P Γ (arg e) I := by
  intro x
  obtain ⟨_,p⟩ := v.shape
  have t := (h _).mp x
  rw [p] at t
  cases t

private theorem startSite (r : ContextInput.Rules P e) :
    ∃ Γ I, Site P e Γ I (sort e) ∧ R P Γ (seven e) (sort e) := by
  have s : R P [] (sort e) (sort e) := .ax r.ax
  have d := NormalIdentity.identity r s s .refl
  have w : R P [] (box e (sort e)) (sort e) := .prod s (.wk s s) (r.rule _)
  have i := Has.wk d w
  have a := Has.wk s w
  have p := Has.prod a (.wk i a) (r.rule _)
  have k := Has.prod p (.wk a p) (r.rule _)
  have b : Site P e (extendBy e [] (box e (sort e)) (wrap (sort e) (sort e)))
      (wrap (sort e) (sort e)) (sort e) :=
    ⟨.wk i k,.start k,.wk (.app (B := sort e) (.start w) a) k,
      .beta (b := var 0) (a := sort e)⟩
  exact ⟨_,_,b,b.success r ((valid b.ty).sorts r.ax)⟩

/-- Arbitrarily long positive examples. The assignment is unique and
    misses the annotation. Both seven-node tests still succeed. -/
theorem control (r : ContextInput.Rules P e) (lo : Nat) :
    ∃ Γ I, Input P e lo Γ I ∧ Exact P e Γ (sh (target e)) ∧
    (¬ R P Γ (arg e) I) ∧ R P Γ (seven e) (sort e) ∧
    R P (post e Γ I) (NormalPair.body e) (sort e) := by
  have grow : ∀ n, ∃ Γ I J, Site P e Γ I J ∧ Suffix P e (2*n) Γ ∧
      CanType P Γ (seven e) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨_,_,z,u⟩ := startSite r
      exact ⟨_,_,_,z,.zero,_,u⟩
    | succ n ih =>
      obtain ⟨_,_,_,z,v,u⟩ := ih
      obtain ⟨h,_,w⟩ := z.follow (n := 2*n) r
      rw [Nat.mul_succ]
      exact ⟨_,_,_,h,w v,(z.repeatIff r).mpr u⟩
  obtain ⟨_,_,_,z,v,u⟩ := grow lo
  obtain ⟨h,a,w⟩ := z.follow (n := 2*lo) r
  have i : Input P e lo _ _ := ⟨h,⟨_,rfl⟩,_,by omega,w v⟩
  have j := h.read r ((z.repeatIff r).mpr u)
  exact ⟨_,_,i,a,a.miss i,j,h.write r j⟩

/-- Even the precise mismatch from the positive control can be required
    in the test. The conclusion tests the unchanged body after the step. -/
def Strict (P : Spec S) (e : S) (lo : Nat) :=
  ∀ ⦃Γ I⦄, Input P e lo Γ I → Exact P e Γ (sh (target e)) →
    CanType P (post e Γ I) (NormalPair.body e)

theorem strictSmall (r : ContextInput.Rules P e) :
    Strict P e lo → SortArgument.Small P e := by
  intro g
  apply Classical.byContradiction
  intro h
  obtain ⟨_,_,i,a,t⟩ := failedExact r h lo
  exact t (i.site.bodyToSeven r (g i a))

theorem strictUniversal (lo : Nat) :
    (∀ (I : Type v) (H : Spec I), EP H) ↔ Strict Universal.Ω none lo :=
  ⟨fun h _ _ i _ => (universal lo).mp h i,
    fun g => SortArgument.smallCriterion.mpr (strictSmall ContextForce.rules g)⟩

theorem strictSingle (lo : Nat) : EP Delay.P ↔ Strict Delay.P () lo :=
  ⟨fun h _ _ i _ => (single lo).mp h i,
    fun g => SortArgument.singleSmall.mpr (strictSmall ⟨trivial,fun _ => trivial⟩ g)⟩

end FrontierResearch.FixedRegularity
