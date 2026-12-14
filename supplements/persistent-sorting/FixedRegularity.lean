import FrontierResearch.NormalPairTest
import FrontierResearch.LambdaInputCriterion

/-! A single contraction on a bound variable. Both declarations are
    sorted, both have the same one-development normal form, and the
    seven nodes being tested never change. -/
namespace FrontierResearch.FixedRegularity
open Tm Regular
open ContextStep (sh)
open NormalIdentity (family checker wrap seven)
open SortArgument (five)
open NormalPair (fn body output)
open PairWitness (box hide ctx)
open Erasing (One)
open HeadCall (CanType)
open ExtraArgument.Fixed (NF)
open Universal (Ω)
universe u v
variable {S : Type u} {P : Spec S} {e p : S} {Γ : List (Tm S)}
  {A B a b I J T V W X U L : Tm S}

/-- The variables g and k are at positions 1 and 0. -/
def arg (e : S) := app (var 1) (sort e)
def use (e : S) (y : Tm S) := app (var 0) (lam (sort e) (sh y))
def site (e : S) (y : Tm S) := app (var 1) (lam (sort e) (sh y))
def old (e : S) (I : Tm S) :=
  hide e I (site e (wrap (sh I) (var 0))) (arg e)
def newD (e : S) (I : Tm S) :=
  hide e I (site e (var 0)) (arg e)
def mid (e : S) (I : Tm S) := use e (wrap I (arg e))
def meet (e : S) := box e (seven e)

structure Site (P : Spec S) (e : S) (Γ : List (Tm S)) (I J : Tm S) : Prop where
  ty : R P Γ I (sort e)
  expect : R P Γ (var 0) (checker e I)
  feed : R P Γ (arg e) J
  step : One I J

theorem useSeven : use e (arg e) = seven e := rfl

theorem instOld (e : S) (I : Tm S) :
    (site e (wrap (sh I) (var 0))).inst (arg e) = mid e I := by
  simp only [site,inst,sub,sh,sub_ren_succ]
  change use e (wrap ((sh I).inst (arg e)) (arg e)) = _
  rw [inst_ren_succ]
  rfl

theorem change (e : S) (I : Tm S) : One (old e I) (newD e I) :=
  .funPos (.body (.cod (NormalPair.rename (.arg (.body
    (.beta (b := var 0) (a := var 1)))) Nat.succ)))

theorem leftHead (e : S) (I : Tm S) :
    WeakHead.Step (old e I) (box e (mid e I)) := by
  rw [← instOld]
  exact PairWitness.root _ _ _ _

theorem rightHead (e : S) (I : Tm S) :
    WeakHead.Step (newD e I) (meet e) :=
  PairWitness.root e I (site e (var 0)) (arg e)

theorem left (e : S) (I : Tm S) : One (old e I) (box e (mid e I)) := by
  rw [← instOld,← PairWitness.openBox]
  exact .beta

theorem right (e : S) (I : Tm S) : One (newD e I) (meet e) := by
  change One _ (box e ((site e (var 0)).inst (arg e)))
  rw [← PairWitness.openBox]
  exact .beta

theorem across (e : S) (I : Tm S) : One (mid e I) (seven e) :=
  .arg (.body (.beta (b := var 0) (a := sh (arg e))))

theorem square (e : S) (I : Tm S) :
    One (old e I) (newD e I) ∧ One (newD e I) (meet e) ∧
    One (old e I) (box e (mid e I)) ∧ One (box e (mid e I)) (meet e) :=
  ⟨change e I,right e I,left e I,.cod (NormalPair.rename (across _ _) Nat.succ)⟩

theorem developed (e : S) (I : Tm S) :
    dev (old e I) = meet e ∧ dev (newD e I) = meet e ∧ dev (mid e I) = seven e :=
  ⟨rfl,rfl,rfl⟩

private theorem appVar {n : Nat} (h : NF a) : NF (app (var n) a) :=
  .app .var h (by intro _ _ u; cases u)

theorem normalSeven (e : S) : NF (seven e) :=
  appVar (.lam .sort (appVar .sort))

theorem normalMeet (e : S) : NF (meet e) :=
  .pi .sort ((normalSeven e).ren Nat.succ)

theorem different (e : S) (I : Tm S) : old e I ≠ newD e I := by
  intro h
  cases h

theorem backward (e : S) (I : Tm S) : ¬ Red (newD e I) (old e I) := by
  intro h
  obtain ⟨_,_,g,_,u⟩ := Root.fromApp h
  rcases u with u | ⟨L,b,u,t⟩
  · cases u
    obtain ⟨_,_,eq,_,l⟩ := Root.fromLam g
    cases eq
    have x : NF (box e (site e (var 0))) :=
      .pi .sort ((show NF (site e (var 0)) from appVar (.lam .sort .var)).ren _)
    cases x.frozen l
  · cases u
    obtain ⟨_,_,eq,_,l⟩ := Root.fromLam g
    cases eq
    have x : NF (box e (site e (var 0))) :=
      .pi .sort ((show NF (site e (var 0)) from appVar (.lam .sort .var)).ren _)
    cases x.frozen l
    obtain ⟨_,_,eq,_,_⟩ := t.pi_inv
    cases eq

private theorem shiftFamily (e : S) (I : Tm S) :
    sh (family e I) = family e (sh I) := by
  simp only [sh,family,ren,ren_ren]
  rfl

private theorem shiftChecker (e : S) (I : Tm S) :
    sh (checker e I) = checker e (sh I) := by
  simp only [sh,checker,family,ren,ren_ren]
  rfl

private theorem form (r : ContextInput.Rules P e) (i : R P Γ I (sort e)) :
    R P Γ (family e I) (sort e) ∧ R P Γ (checker e I) (sort e) := by
  have t := (valid i).sorts r.ax
  have p := Has.prod t (.wk i t) (r.rule _)
  exact ⟨p,.prod p (.wk t p) (r.rule _)⟩

private theorem check (r : ContextInput.Rules P e) (i : R P Γ I (sort e))
    {k : Nat} (d : R P Γ (var k) (checker e I)) (y : R P Γ a I) :
    R P Γ (app (var k) (lam (sort e) (sh a))) (sort e) :=
  .app (B := sort e) d (.abs (.wk y ((valid i).sorts r.ax)) (form r i).1)

theorem Site.underBinder (z : Site P e Γ I J) (r : ContextInput.Rules P e) :
    R P (I :: Γ) (var 0) (sh I) ∧
    R P (I :: Γ) (lam (sh I) (var 0)) (pi (sh I) (sh (sh I))) ∧
    R P (I :: Γ) (site e (wrap (sh I) (var 0))) (sort e) ∧
    R P (I :: Γ) (site e (var 0)) (sort e) := by
  have i := z.ty
  have y := Has.start i
  have d : R P (I :: Γ) (var 1) (sh (checker e I)) := .wk z.expect i
  rw [shiftChecker] at d
  have t := Has.wk i i
  have a := NormalIdentity.identity r t y .refl
  exact ⟨y,.abs (.start t) (.prod t (.wk t t) (r.rule _)),check r t d a,check r t d y⟩

theorem Site.hide (z : Site P e Γ I J) (r : ContextInput.Rules P e)
    (x : R P (I :: Γ) b (sort e)) : R P Γ (PairWitness.hide e I b (arg e)) (sort e) := by
  have s := (valid x).sorts r.ax
  have y := Has.abs (.prod s (.wk x s) (r.rule _)) (.prod z.ty s (r.rule _))
  exact .app (B := sort e) (.reduce rfl y (.pi z.step.red .refl)) z.feed

theorem Site.typed (z : Site P e Γ I J) (r : ContextInput.Rules P e) :
    R P Γ (old e I) (sort e) ∧ R P Γ (newD e I) (sort e) ∧
    R P Γ (mid e I) (sort e) ∧ R P Γ (box e (mid e I)) (sort e) := by
  obtain ⟨_,_,p,q⟩ := z.underBinder r
  have t : R P Γ (mid e I) (sort e) :=
    check r z.ty z.expect (NormalIdentity.identity r z.ty z.feed z.step.red)
  exact ⟨z.hide r p,z.hide r q,t,(form r t).1⟩

/-- W is the declaration in the five-node problem. The result J of
    its first projection need not have an R type. -/
structure Failure (P : Spec S) (e : S) (Γ : List (Tm S)) (W I J : Tm S) : Prop where
  domain : R P Γ W (sort e)
  precursor : R P Γ I (sort e)
  result : One I J
  expose : Red W (box e J)
  bad : ¬ CanType P (W :: Γ) (five e)

theorem first (h : ¬ SortArgument.Small P e) :
    ∃ Γ W I J, Failure P e Γ W I J := by
  apply Classical.byContradiction
  intro n
  apply h
  intro Γ A b a I w i u
  exact Classical.byContradiction fun no =>
    n ⟨_,_,_,_,w,i,u,(PairWitness.root _ _ _ _).red,no⟩

def extendBy (e : S) (Γ : List (Tm S)) (W I : Tm S) :=
  checker e (sh I) :: W :: Γ

theorem Failure.grow (h : Failure P e Γ W I J) (r : ContextInput.Rules P e) :
    Site P e (extendBy e Γ W I) (sh (sh I)) (sh (sh J)) ∧
    ¬ CanType P (extendBy e Γ W I) (seven e) := by
  have t := Has.wk h.precursor h.domain
  have k := (form r t).2
  have y := SortArgument.applyAtSort r h.domain h.expose
  unfold PairWitness.up at y
  rw [inst_ren_succ] at y
  refine ⟨⟨.wk t k,?_,.wk y k,NormalPair.rename (NormalPair.rename h.result _) _⟩,
    fun z => h.bad (NormalIdentity.remove (valid y) z)⟩
  rw [← shiftChecker]
  exact .start k

theorem Site.next (z : Site P e Γ I J) (r : ContextInput.Rules P e)
    (b : ¬ CanType P Γ (seven e)) :
    Failure P e Γ (newD e I) (mid e I) (seven e) := by
  obtain ⟨_,w,i,_⟩ := z.typed r
  refine ⟨w,i,across _ _,(rightHead _ _).red,?_⟩
  intro c
  obtain ⟨_,q,k⟩ := SortArgument.extract r w
    (.cons (rightHead e I) .nil) c
  cases NormalIdentity.fixed q
  exact b k

theorem Failure.next (h : Failure P e Γ W I J) (r : ContextInput.Rules P e) :
    Failure P e (extendBy e Γ W I) (newD e (sh (sh I)))
      (mid e (sh (sh I))) (seven e) :=
  (h.grow r).1.next r (h.grow r).2

/-- The contexts grow by two actual declarations at each step. -/
structure Frame (S : Type u) where
  baseCtx : List (Tm S)
  decl : Tm S
  input : Tm S
  result : Tm S

def Frame.next (e : S) (t : Frame S) : Frame S :=
  ⟨extendBy e t.baseCtx t.decl t.input, newD e (sh (sh t.input)),
    mid e (sh (sh t.input)), seven e⟩

def Frame.walk (e : S) (t : Frame S) : Nat → Frame S
  | 0 => t
  | n+1 => (t.walk e n).next e

def Frame.fails (P : Spec S) (e : S) (t : Frame S) :=
  Failure P e t.baseCtx t.decl t.input t.result

theorem Frame.length (e : S) (t : Frame S) (n : Nat) :
    (t.walk e n).baseCtx.length = t.baseCtx.length + 2 * n := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    change (t.walk e n).baseCtx.length + 2 = _
    omega

theorem Frame.run {t : Frame S} (r : ContextInput.Rules P e) (h : t.fails P e) (n : Nat) :
    (t.walk e n).fails P e := by
  induction n with
  | zero => exact h
  | succ n ih => exact Failure.next ih r

/-- Each of the newest n declarations has an R sort in its prefix
    and one ordinary contraction to a normal form. -/
inductive Suffix (P : Spec S) (e : S) : Nat → List (Tm S) → Prop where
  | zero {Γ : List (Tm S)} : Suffix P e 0 Γ
  | more {n : Nat} {Γ : List (Tm S)} {A X : Tm S} : Suffix P e n Γ → R P Γ A (sort e) → One A X → NF X →
      Suffix P e (n+1) (A :: Γ)

theorem Suffix.length {n} (s : Suffix P e n Γ) : n ≤ Γ.length := by
  induction s with
  | zero => exact Nat.zero_le _
  | more _ _ _ _ ih => exact Nat.succ_le_succ ih

theorem checkStep (e : S) (d : One I J) :
    One (checker e I) (checker e J) :=
  .dom (.cod (NormalPair.rename d Nat.succ))

theorem checkNormal (e : S) (n : NF I) : NF (checker e I) :=
  .pi (.pi .sort (n.ren _)) .sort

theorem Frame.suffix {t : Frame S} (r : ContextInput.Rules P e)
    (h : t.fails P e) (n : Nat) :
    Suffix P e (2*n) (t.walk e (n+1)).baseCtx := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    have z : Failure P e _ _ _ _ := Frame.run r h (n+1)
    have v := (form r (.wk z.precursor z.domain)).2
    rw [Nat.mul_succ]
    exact .more (.more ih z.domain (right _ _) (normalMeet _)) v
      (checkStep e (NormalPair.rename z.result _)) (checkNormal e ((normalSeven e).ren _))

/-- The argument's actual type has fixed normal syntax. The domain
    that it misses itself reduces to that type by just one step. -/
structure Input (P : Spec S) (e : S) (lo : Nat) (Γ : List (Tm S)) (I : Tm S) : Prop where
  site : Site P e Γ I (sh (sh (seven e)))
  shape : ∃ X, I = sh (sh (mid e X))
  short : ∃ n, lo < n ∧ Suffix P e n Γ

variable {lo : Nat}

theorem Frame.large {t : Frame S} (r : ContextInput.Rules P e)
    (h : t.fails P e) (lo : Nat) :
    ∃ Γ I, Input P e lo Γ I ∧ ¬ CanType P Γ (seven e) := by
  let u := t.walk e lo
  have f : Failure P e u.baseCtx u.decl u.input u.result := Frame.run r h lo
  obtain ⟨a,b⟩ := (f.next r).grow r
  exact ⟨_,_,⟨a,⟨_,rfl⟩,2*(lo+1),by omega,Frame.suffix r h (lo+1)⟩,b⟩

theorem existsBad (r : ContextInput.Rules P e) (h : ¬ SortArgument.Small P e)
    (lo : Nat) : ∃ Γ I, Input P e lo Γ I ∧ ¬ CanType P Γ (seven e) := by
  obtain ⟨Δ,W,A,B,h⟩ := first h
  exact Frame.large (t := ⟨Δ,W,A,B⟩) r h lo

/-- A fresh checker precedes the declaration being changed. -/
def base (e : S) (Γ : List (Tm S)) (I : Tm S) :=
  checker e (mid e I) :: Γ
def prev (e : S) (Γ : List (Tm S)) (I : Tm S) :=
  sh (old e I) :: base e Γ I
def post (e : S) (Γ : List (Tm S)) (I : Tm S) :=
  sh (newD e I) :: base e Γ I
def full (e : S) (Γ : List (Tm S)) (I : Tm S) :=
  ctx (base e Γ I) (fn e (sh (old e I))) (sh (newD e I))

theorem Site.prepare (z : Site P e Γ I J) (r : ContextInput.Rules P e) :
    R P (base e Γ I) (sh (old e I)) (sort e) ∧
    R P (base e Γ I) (sh (newD e I)) (sort e) ∧
    R P (prev e Γ I) (body e) (sort e) ∧
    R P (base e Γ I) (fn e (sh (old e I))) (sort e) := by
  obtain ⟨x,y,i,v⟩ := z.typed r
  have a := (form r i).2
  have t := Has.wk x a
  have w := Has.wk y a
  have m : R P (prev e Γ I) (var 0) (sh (sh (family e (mid e I)))) :=
    .reduce rfl (.start t) (((left e I).red.ren _).ren _)
  have u : R P (prev e Γ I) (var 1) (sh (sh (checker e (mid e I)))) :=
    .wk (.start a) t
  have b : R P (prev e Γ I) (sh (sh (family e (mid e I)))) (sort e) :=
    .wk (.wk v a) t
  rw [shiftFamily,shiftFamily] at m b
  have s := (valid m).sorts r.ax
  have c := Has.app m s
  change R P _ (SortArgument.call e) ((sh (sh (sh (mid e I)))).inst (sort e)) at c
  rw [inst_ren_succ] at c
  have l : R P (prev e Γ I) (five e) (family e (sh (sh (mid e I)))) :=
    .abs (.wk c s) b
  rw [shiftChecker,shiftChecker] at u
  have f : R P (prev e Γ I) (body e) (sort e) := .app (B := sort e) u l
  exact ⟨t,w,f,.prod t f (r.rule _)⟩

theorem Site.unique (z : Site P e Γ I J) (r : ContextInput.Rules P e) :
    R P (full e Γ I) PairWitness.call T ↔ T = output e := by
  obtain ⟨_,w,_,f⟩ := z.prepare r
  unfold full
  rw [PairWitness.principal f w (A := sh (old e I)) (B := body e)
    .nil (.red ((change e I).red.ren Nat.succ))]
  exact ⟨fun h => NormalPair.normal (i := 2) (j := 2) h,by rintro rfl; exact .refl⟩

theorem Site.ordinary (z : Site P e Γ I J) (r : ContextInput.Rules P e) :
    D P (post e Γ I) (body e) (sort e) := by
  obtain ⟨t,w,u,_⟩ := z.prepare r
  have h : MapTo P .ordinary (prev e Γ I) (post e Γ I) var := by
    have p := Subject.sound w
    refine ⟨valid (Has.start p),?_⟩
    intro j A d
    rw [sub_id]
    cases d with
    | zero =>
      exact .conv rfl (.start p) (.wk (Subject.sound t) p)
        (.symm (.red (((change e I).red.ren _).ren _)))
    | succ l => exact (valid (Has.start p)).vars (.succ l)
  have g := transport (Subject.sound u) h
  rwa [sub_id] at g

theorem Site.outputToBody (z : Site P e Γ I J) (r : ContextInput.Rules P e)
    (u : CanType P (full e Γ I) (output e)) :
    CanType P (post e Γ I) (body e) := by
  have w := (z.prepare r).2.1
  obtain ⟨_,p,h⟩ := ContextForce.drop ((valid w).extend w)
    (W := sh (fn e (sh (old e I)))) (m := body e) ⟨_,.refl,u⟩
  cases NormalPair.normal (i := 1) (j := 1) p
  exact h

theorem Site.bodyToSeven (z : Site P e Γ I J) (r : ContextInput.Rules P e)
    (u : CanType P (post e Γ I) (body e)) : CanType P Γ (seven e) := by
  obtain ⟨_,w,i,_⟩ := z.typed r
  obtain ⟨_,t⟩ := u
  obtain ⟨_,_,_,l,_⟩ := Pair.appInv t
  have a := NormalPair.discard r i w ⟨_,l⟩
  obtain ⟨_,p,h⟩ := SortArgument.extract r w (.cons (rightHead _ _) .nil) a
  cases NormalIdentity.fixed p
  exact h

private theorem normalType (n : NF a) (t : CanType P Γ a)
    (w : D P Γ a (sort e)) : R P Γ a (sort e) := by
  obtain ⟨_,d⟩ := t
  obtain ⟨_,s⟩ := ProductHead.someSort d w
  exact n.retype s w

theorem Site.read (z : Site P e Γ I J) (r : ContextInput.Rules P e)
    (t : CanType P Γ (seven e)) : R P Γ (seven e) (sort e) :=
  normalType (normalSeven e) t
    (Subject.reduction (Subject.sound (z.typed r).2.2.1) (across _ _).red)

theorem Site.write (z : Site P e Γ I J) (r : ContextInput.Rules P e)
    (t : R P Γ (seven e) (sort e)) : R P (post e Γ I) (body e) (sort e) := by
  have w := (z.prepare r).2.1
  have h := (form r (z.typed r).2.2.1).2
  have u : R P (post e Γ I) (var 1) (sh (sh (checker e (seven e)))) :=
    .reduce rfl (.wk (.start h) w) (((checkStep e (across e I)).red.ren _).ren _)
  have m : R P (post e Γ I) (var 0) (sh (sh (family e (seven e)))) :=
    .reduce rfl (.start w) (((right e I).red.ren _).ren _)
  have b : R P (post e Γ I) (sh (sh (family e (seven e)))) (sort e) :=
    .wk (.wk (form r t).1 h) w
  rw [shiftFamily,shiftFamily] at m b
  have s := (valid m).sorts r.ax
  have c := Has.app m s
  change R P _ (SortArgument.call e) ((sh (sh (sh (seven e)))).inst (sort e)) at c
  rw [inst_ren_succ] at c
  have l : R P (post e Γ I) (five e) (family e (sh (sh (seven e)))) :=
    .abs (.wk c s) b
  rw [shiftChecker,shiftChecker] at u
  exact .app (B := sort e) u l

theorem Site.bodyIff (z : Site P e Γ I J) (r : ContextInput.Rules P e) :
    CanType P (post e Γ I) (body e) ↔ R P Γ (seven e) (sort e) :=
  ⟨fun t => z.read r (z.bodyToSeven r t),fun t => ⟨_,z.write r t⟩⟩

theorem Site.outputIff (z : Site P e Γ I J) (r : ContextInput.Rules P e) :
    CanType P (full e Γ I) (output e) ↔ R P Γ (seven e) (sort e) := by
  constructor
  · exact fun t => (z.bodyIff r).mp (z.outputToBody r t)
  · intro t
    obtain ⟨_,w,_,f⟩ := z.prepare r
    exact ⟨_,Has.wk (z.write r t) (.wk f w)⟩

theorem Site.meetIff (z : Site P e Γ I J) (r : ContextInput.Rules P e) :
    CanType P Γ (meet e) ↔ R P Γ (seven e) (sort e) := by
  constructor
  · intro v
    have s := (valid z.ty).sorts r.ax
    obtain ⟨_,x⟩ := v
    obtain ⟨_,c⟩ := codomain x
    have d := instantiate c s
    rw [PairWitness.up,inst_ren_succ] at d
    exact z.read r ⟨_,d⟩
  · exact fun t => ⟨_,(form r t).1⟩

/-- The original and changed declarations both have R sort e.
    The question concerns only the fixed normal output. -/
def BodyTest (P : Spec S) (e : S) (lo : Nat) :=
  ∀ ⦃Γ I⦄, Input P e lo Γ I → CanType P (post e Γ I) (body e)
def PairTest (P : Spec S) (e : S) (lo : Nat) :=
  ∀ ⦃Γ I⦄, Input P e lo Γ I → CanType P (full e Γ I) (output e)
def MeetTest (P : Spec S) (e : S) (lo : Nat) :=
  ∀ ⦃Γ I⦄, Input P e lo Γ I → CanType P Γ (meet e)

theorem ofEP (r : ContextInput.Rules P e) (h : EP P) : BodyTest P e lo := by
  intro Γ I u
  exact ⟨_,Repair.exactSort (Repair.drop (h _ _ _ (u.site.ordinary r)))⟩

theorem sufficient (r : ContextInput.Rules P e) (h : BodyTest P e lo) :
    SortArgument.Small P e := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,u,n⟩ := existsBad r no lo
  exact n (u.site.bodyToSeven r (h u))

theorem pairIff (r : ContextInput.Rules P e) :
    BodyTest P e lo ↔ PairTest P e lo := by
  constructor
  · intro h Γ I u
    exact (u.site.outputIff r).mpr ((u.site.bodyIff r).mp (h u))
  · intro h Γ I u
    exact u.site.outputToBody r (h u)

theorem meetIff (r : ContextInput.Rules P e) :
    BodyTest P e lo ↔ MeetTest P e lo := by
  constructor
  · intro h Γ I u
    exact (u.site.meetIff r).mpr ((u.site.bodyIff r).mp (h u))
  · intro h Γ I u
    exact (u.site.bodyIff r).mpr ((u.site.meetIff r).mp (h u))

theorem universal (lo : Nat) :
    (∀ (I : Type v) (H : Spec I), EP H) ↔ BodyTest Ω none lo :=
  ⟨fun h => ofEP ContextForce.rules (HeadCall.fixed.mpr (HeadCall.universal.mp h)),
    fun h => SortArgument.smallCriterion.mpr (sufficient ContextForce.rules h)⟩

theorem single (lo : Nat) : EP Delay.P ↔ BodyTest Delay.P () lo :=
  ⟨ofEP ⟨trivial,fun _ => trivial⟩,fun h =>
    SortArgument.singleSmall.mpr (sufficient ⟨trivial,fun _ => trivial⟩ h)⟩

end FrontierResearch.FixedRegularity
