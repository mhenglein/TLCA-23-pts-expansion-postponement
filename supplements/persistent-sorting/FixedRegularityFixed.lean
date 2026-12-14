import FixedRegularity

/-! All positions of the fixed subject and its fixed assigned type are
    prescribed. No assumption about the shape of the context is needed. -/
namespace FrontierResearch.FixedRegularity
open Tm Regular
open ContextStep (sh)
open SortArgument (five call)
open NormalIdentity (checker seven)
open HeadCall (CanType)
open ExtraArgument.Fixed (NF)
open Universal (Ω)
open Erasing (One)
universe u v
variable {S : Type u} {P : Spec S} {e : S} {Γ : List (Tm S)}
  {a b I J T V W X U L : Tm S} {lo : Nat}

abbrev target (e : S) := sh (seven e)

theorem fixedTerms (e : S) :
    call e = app (var 0) (sort e) ∧
    target e = app (var 1) (lam (sort e) (app (var 3) (sort e))) ∧
    NF (call e) ∧ NF (target e) ∧ PairWitness.nodes (call e) = 3 ∧
    PairWitness.nodes (target e) = 7 :=
  ⟨rfl,rfl,.app .var .sort (by intro _ _ x; cases x),(normalSeven e).ren _,rfl,rfl⟩

theorem Site.principal (z : Site P e Γ I J) (r : ContextInput.Rules P e) :
    R P (newD e I :: Γ) (call e) T ↔ T = target e := by
  have w := (z.typed r).2.1
  constructor
  · intro y
    have h := SortArgument.principal
      (B := sh (seven e)) (.cons (rightHead e I) .nil) y
    rw [inst_ren_succ] at h
    exact (fixedTerms e).2.2.2.1.frozen h
  · rintro rfl
    have h := SortArgument.applyAtSort r w (rightHead e I).red
    rw [PairWitness.up,inst_ren_succ] at h
    exact h

theorem Site.targetIff (z : Site P e Γ I J) (r : ContextInput.Rules P e) :
    CanType P (newD e I :: Γ) (target e) ↔ R P Γ (seven e) (sort e) := by
  constructor
  · intro y
    obtain ⟨_,d,t⟩ := ContextForce.drop (valid z.ty)
      (W := newD e I) (m := seven e) ⟨_,.refl,y⟩
    cases NormalIdentity.fixed d
    exact z.read r t
  · exact fun y => ⟨_,Has.wk y (z.typed r).2.1⟩

def Fixed (P : Spec S) (e : S) :=
  ∀ ⦃Γ⦄, R P Γ (call e) (target e) → CanType P Γ (target e)

def Only (P : Spec S) (e : S) (lo : Nat) :=
  ∀ ⦃Γ n⦄, lo < n → Suffix P e n Γ →
    (∀ T, R P Γ (call e) T ↔ T = target e) → CanType P Γ (target e)

theorem fixedOfEP (h : EP P) : Fixed P e := by
  intro Γ x
  obtain ⟨_,d⟩ := Pair.appSort x
  exact ⟨_,Repair.exactSort (Repair.drop (h _ _ _ d))⟩

theorem Fixed.only (h : Fixed P e) : Only P e lo :=
  fun _ _ _ _ g => h ((g _).mpr rfl)

theorem Only.body (r : ContextInput.Rules P e) (h : Only P e lo) : BodyTest P e lo := by
  intro Γ I z
  obtain ⟨n,l,s⟩ := z.short
  have w := (z.site.typed r).2.1
  have t := h (Nat.lt_succ_of_lt l) (.more s w (right e I) (normalMeet e))
    (fun _ => z.site.principal r)
  exact (z.site.bodyIff r).mpr ((z.site.targetIff r).mp t)

theorem fixedUniversal : (∀ (I : Type v) (H : Spec I), EP H) ↔ Fixed Ω none :=
  ⟨fun h => fixedOfEP (HeadCall.fixed.mpr (HeadCall.universal.mp h)),
    fun h => (universal 0).mpr (Only.body ContextForce.rules h.only)⟩

theorem fixedSingle : EP Delay.P ↔ Fixed Delay.P () :=
  ⟨fixedOfEP,fun h => (single 0).mpr (Only.body ⟨trivial,fun _ => trivial⟩ h.only)⟩

theorem onlyUniversal (lo : Nat) :
    (∀ (I : Type v) (H : Spec I), EP H) ↔ Only Ω none lo :=
  ⟨fun h => (fixedUniversal.mp h).only,
    fun h => (universal lo).mpr (Only.body ContextForce.rules h)⟩

theorem onlySingle (lo : Nat) : EP Delay.P ↔ Only Delay.P () lo :=
  ⟨fun h => (fixedSingle.mp h).only,
    fun h => (single lo).mpr (Only.body ⟨trivial,fun _ => trivial⟩ h)⟩

/-- Even the same two *normal* targets suffice for all the declarations
    in an arbitrarily long suffix. Each is tested in its actual prefix. -/
inductive Missing (P : Spec S) (e : S) : Nat → List (Tm S) → Prop where
  | start {Γ : List (Tm S)} : Missing P e 0 Γ
  | add {n : Nat} {Γ : List (Tm S)} {A X : Tm S} :
    Missing P e n Γ → R P Γ A (sort e) → One A X →
    (X = meet e ∨ X = checker e (target e)) →
    (¬ CanType P Γ X) → Missing P e (n+1) (A :: Γ)

theorem Missing.short {n} (d : Missing P e n Γ) : Suffix P e n Γ := by
  induction d with
  | start => exact .zero
  | add _ w h f _ ih =>
    refine .more ih w h ?_
    rcases f with rfl | rfl
    · exact normalMeet e
    · exact checkNormal e (fixedTerms e).2.2.2.1

theorem Site.forceTwo {n} (z : Site P e Γ I J) (r : ContextInput.Rules P e)
    (b : ¬ CanType P Γ (seven e)) (c : Missing P e n Γ) :
    Missing P e (n+2) (extendBy e Γ (newD e I) (mid e I)) := by
  obtain ⟨_,w,i,_⟩ := z.typed r
  have u : ¬ CanType P Γ (meet e) :=
    fun k => b ⟨_,(z.meetIff r).mp k⟩
  have t := Missing.add c w (right e I) (.inl rfl) u
  have y : R P Γ (checker e (mid e I)) (sort e) := by
    have p : R P Γ (sort e) (sort e) := (valid i).sorts r.ax
    have l := (z.typed r).2.2.2
    exact .prod l (.wk p l) (r.rule _)
  have q : R P (newD e I :: Γ) (sh (checker e (mid e I))) (sort e) := .wk y w
  have e' : sh (checker e (mid e I)) = checker e (sh (mid e I)) := by
    simp only [checker,NormalIdentity.family,sh,ren,ren_ren]
    rfl
  rw [e'] at q
  refine .add t q (checkStep _ (NormalPair.rename (across e I) _)) (.inr rfl) ?_
  rintro ⟨_,a⟩
  obtain ⟨_,l⟩ := domain a
  obtain ⟨_,d⟩ := codomain l
  have h := instantiate d ((valid q).sorts r.ax)
  rw [inst_ren_succ] at h
  exact b ⟨_,(z.targetIff r).mp ⟨_,h⟩⟩

/-- Start after two new declarations that may still include the original
    unsorted expression. Each successive pair has only the fixed targets. -/
theorem Frame.absence {t : Frame S} (r : ContextInput.Rules P e)
    (h : t.fails P e) (n : Nat) :
    Missing P e (2*n) (t.walk e (n+1)).baseCtx := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    have f : Failure P e _ _ _ _ := Frame.run r h n
    obtain ⟨z,b⟩ := f.grow r
    rw [Nat.mul_succ]
    exact z.forceTwo r b ih

theorem longFailure (r : ContextInput.Rules P e) (h : ¬ SortArgument.Small P e)
    (n : Nat) :
    ∃ Γ, Missing P e (2*n+1) Γ ∧ (∀ T, R P Γ (call e) T ↔ T = target e) ∧
      ¬ CanType P Γ (target e) := by
  obtain ⟨Δ,W,A,B,t⟩ := first h
  let f : Frame S := ⟨Δ,W,A,B⟩
  have u : Failure P e _ _ _ _ := Frame.run (t := f) r t n
  obtain ⟨z,b⟩ := u.grow r
  exact ⟨_,.add (Frame.absence (t := f) r t n) (z.typed r).2.1 (right _ _)
    (.inl rfl) (fun y => b ⟨_,(z.meetIff r).mp y⟩),fun _ => z.principal r,
    fun y => b ⟨_,(z.targetIff r).mp y⟩⟩

def Witness (P : Spec S) (e : S) (n : Nat) :=
  ∃ Γ, Missing P e (2*n+1) Γ ∧ (∀ T, R P Γ (call e) T ↔ T = target e) ∧
      ¬ CanType P Γ (target e)

theorem refute {n} (w : Witness P e n) : ¬ Fixed P e := by
  obtain ⟨_,_,u,h⟩ := w
  exact fun g => h (g ((u _).mpr rfl))

theorem missingUniversal (n : Nat) :
    (¬ ∀ (I : Type v) (H : Spec I), EP H) ↔ Witness Ω none n :=
  ⟨fun h => longFailure ContextForce.rules (mt SortArgument.smallCriterion.mpr h) n,
    fun w => mt fixedUniversal.mp (refute w)⟩

theorem missingSingle (n : Nat) : ¬ EP Delay.P ↔ Witness Delay.P () n :=
  ⟨fun h => longFailure ⟨trivial,fun _ => trivial⟩ (mt SortArgument.singleSmall.mpr h) n,
    fun w => mt fixedSingle.mp (refute w)⟩

/-- A fixed substitution with a normal argument. The binder is used
    only as a value, has no product reduct, and its type reduces to a
    fixed neutral normal form in one step. -/
def bareCall (e : S) (I : Tm S) := app (lam I (site e (var 0))) (arg e)

theorem Input.simpleCall (w : Input P e lo Γ I) (r : ContextInput.Rules P e) :
    SortWitness.NoPi I ∧ SortWitness.NoSort I ∧ NF (arg e) ∧ NF (FixedRegularity.site e (var 0)) ∧
    NF (sh (target e)) ∧ One I (sh (target e)) ∧
    R P Γ (bareCall e I) (sort e) ∧ One (bareCall e I) (seven e) ∧
    dev (bareCall e I) = seven e := by
  obtain ⟨X,h⟩ := w.shape
  have np : SortWitness.NoPi I := by
    intro _ _ p
    rw [h] at p
    obtain ⟨_,q,_⟩ := ContextForce.spine p
    cases q
  have ns : SortWitness.NoSort I := by
    intro _ p
    rw [h] at p
    obtain ⟨_,q,_⟩ := ContextForce.spine p
    cases q
  have t := w.site
  have y := (t.underBinder r).2.2.2
  have k := Has.abs y (.prod t.ty ((valid y).sorts r.ax) (r.rule _))
  exact ⟨np,ns,.app .var .sort (by intro _ _ u; cases u),
    .app .var (.lam .sort .var) (by intro _ _ u; cases u),
    (fixedTerms e).2.2.2.1.ren _,t.step,
    .app (B := sort e) (.reduce rfl k (.pi t.step.red .refl)) t.feed,
    .beta (b := FixedRegularity.site e (var 0)) (a := arg e),rfl⟩

section Sharp
open PairWitness (nodes)
variable {Δ : List (Tm Unit)} {m t : Tm Unit}

private theorem positive (m : Tm S) : 0 < nodes m := by
  cases m <;> simp [nodes] <;> omega

/-- No restriction to applications, normal terms or normal assignments. -/
theorem lowerBound (unique : ∀ A, R Delay.P Δ m A ↔ A = t)
    (h : ¬ CanType Delay.P Δ t) : 3 ≤ nodes m ∧ 7 ≤ nodes t := by
  have a := (unique _).mpr rfl
  have v := valid a
  constructor
  · cases m with
    | var i =>
      cases Uniqueness.view (Subject.sound a) with
      | varAt l _ =>
        have e := (unique _).mp (v.vars l)
        obtain ⟨_,j⟩ := FailedReturn.assigned v l
        exact (h ⟨_,e ▸ j⟩).elim
    | sort s =>
      have e := (unique (sort ())).mp (v.sorts trivial)
      exact (h ⟨sort (),e ▸ v.sorts trivial⟩).elim
    | pi x y | lam x y | app x y =>
      have := positive x
      have := positive y
      simp only [nodes]
      omega
  · have y : D Delay.P Δ t (sort ()) := by
      rcases regular (Subject.sound a) with ⟨_,rfl⟩ | ⟨_,s⟩
      · exact (valid (Subject.sound a)).sorts trivial
      · exact s
    exact Nat.le_of_not_lt (fun n => h ⟨_,NormalIdentity.shorter
      (Uniqueness.functionalReforms Reflection.oneSort.1) v y n⟩)

theorem sharp (n : Nat) : ¬ EP Delay.P ↔
    ∃ Δ m t, Missing Delay.P () (2*n+1) Δ ∧ NF m ∧ NF t ∧
      nodes m = 3 ∧ nodes t = 7 ∧
      (∀ A, R Delay.P Δ m A ↔ A = t) ∧ ¬ CanType Delay.P Δ t := by
  constructor
  · intro h
    obtain ⟨_,d,g,b⟩ := (missingSingle n).mp h
    obtain ⟨_,_,a,y,c,u⟩ := fixedTerms ()
    exact ⟨_,_,_,d,a,y,c,u,g,b⟩
  · rintro ⟨_,_,_,_,_,_,_,_,g,b⟩ ep
    have a := (g _).mpr rfl
    rcases regular (Subject.sound a) with ⟨_,rfl⟩ | ⟨_,s⟩
    · exact b ⟨sort (),(valid a).sorts trivial⟩
    · exact b ⟨_,Repair.exactSort (Repair.drop (ep _ _ _ s))⟩

end Sharp
end FrontierResearch.FixedRegularity
