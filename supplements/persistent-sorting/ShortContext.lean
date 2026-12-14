import FixedRegularityFixed
import FrontierResearch.NormalTelescope

/-! Close a prefix by one declaration at a time. A projection under
    two binders is used in place of the variable g. All its reducts
    must still be read at assignments below g's declaration. -/
namespace FrontierResearch.ShortContext
open Tm Regular
open ContextStep (sh underOne)
open NormalIdentity (checker family)
open FixedRegularity (Failure)
open HeadCall (CanType Recover)
open ExtraArgument.Fixed (NF NonLam)
open PairWitness (box hide)
open SortArgument (call five)
open Erasing (One)
universe u v
variable {S : Type u} {P : Spec S} {e p : S} {Γ Δ : List (Tm S)}
  {A B C L W X Y T U I J E a b m f g w t : Tm S}

def proj (A B : Tm S) := lam A (lam B (var 0))
def pick (A B : Tm S) := app (proj A B) (var 1)
def both (A B : Tm S) := app (pick A B) (var 0)
def cast (B : Tm S) := app (lam B (var 0)) (var 0)

private theorem lamId (r : Red (lam A (var 0)) t) :
    ∃ B, t = lam B (var 0) ∧ Red A B := by
  obtain ⟨_,_,rfl,x,y⟩ := Root.fromLam r
  cases NF.var.frozen y
  exact ⟨_,rfl,x⟩

private theorem shape (r : Red (pick A B) t) :
    (∃ C D, t = pick C D ∧ Red B D) ∨
    (∃ D, t = lam D (var 0) ∧ Red (B.inst (var 1)) D) := by
  obtain ⟨_,_,p,q,u⟩ := Root.fromApp r
  cases NF.var.frozen q
  obtain ⟨_,_,rfl,_,h⟩ := Root.fromLam p
  obtain ⟨_,rfl,l⟩ := lamId h
  rcases u with eq | ⟨_,_,eq,s⟩
  · exact .inl ⟨_,_,eq,l⟩
  · cases eq
    obtain ⟨_,eq,j⟩ := lamId s
    exact .inr ⟨_,eq,(l.sub _).trans j⟩

theorem stages (r : Red (both A B) t) :
    (∃ C D, t = both C D ∧ Red B D) ∨
    (∃ D, t = cast D ∧ Red (B.inst (var 1)) D) ∨ t = var 0 := by
  obtain ⟨_,_,p,q,u⟩ := Root.fromApp r
  cases NF.var.frozen q
  rcases shape p with ⟨_,_,rfl,l⟩ | ⟨_,rfl,l⟩
  · rcases u with eq | ⟨_,_,eq,_⟩
    · exact .inl ⟨_,_,eq,l⟩
    · cases eq
  · rcases u with eq | ⟨_,_,eq,s⟩
    · exact .inr (.inl ⟨_,eq,l⟩)
    · cases eq
      exact .inr (.inr (NF.var.frozen s))

theorem neverLam (r : Red (both A B) t) : NonLam t := by
  intro _ _ u
  rcases stages r with ⟨_,_,rfl,_⟩ | ⟨_,rfl,_⟩ | rfl <;> cases u

private theorem lambdaType (d : R P Γ (lam B (var 0)) T) :
    Red (pi B (sh B)) T := by
  obtain ⟨_,_,r,y,_⟩ := Repair.generation d
  exact (Red.pi .refl (Pair.varInv y .zero)).trans r

private theorem projectionType (d : R P Γ (proj A B) T) :
    Red (pi A (pi B (sh B))) T := by
  obtain ⟨_,_,r,y,_⟩ := Repair.generation d
  exact (Red.pi .refl (lambdaType y)).trans r

private theorem useId (d : R P Γ (app f a) T)
    (h : ∀ {X}, R P Γ f X → Red (pi B (sh B)) X) : Red B T := by
  obtain ⟨_,_,x,_,t⟩ := Pair.appInv d
  obtain ⟨_,_,eq,_,r⟩ := (h x).pi_inv
  cases eq
  have z := (r.sub (single a)).trans t
  rw [← inst,inst_ren_succ] at z
  exact z

private theorem pickType (d : R P Γ (pick A B) T) :
    Red (pi (B.inst (var 1)) (sh (B.inst (var 1)))) T := by
  obtain ⟨_,_,x,_,t⟩ := Pair.appInv d
  obtain ⟨_,_,eq,_,r⟩ := (projectionType x).pi_inv
  cases eq
  have z := (r.sub (single (var 1))).trans t
  rw [sub,sh,sub_ren_succ] at z
  exact z

/-- Even a partly contracted projection can be replaced by g at
    exactly the assignment used by the surrounding derivation. -/
theorem replay (l : Lookup Γ 0 (B.inst (var 1))) (r : Red (both A B) t)
    (d : R P Γ t T) : R P Γ (var 0) T := by
  rcases stages r with ⟨C,D,rfl,k⟩ | ⟨D,rfl,k⟩ | rfl
  · have j : Red (D.inst (var 1)) T := useId d pickType
    exact .reduce rfl ((valid d).vars l) ((k.sub _).trans j)
  · exact .reduce rfl ((valid d).vars l) (k.trans (useId d lambdaType))
  · exact d

theorem replayCall (l : Lookup Γ 0 (B.inst (var 1)))
    (r : Red (app (both A B) (sort e)) t) (d : R P Γ t T) :
    R P Γ (call e) T := by
  obtain ⟨_,_,p,q,u⟩ := Root.fromApp r
  cases q.fromSort
  rcases u with u | ⟨_,_,u,_⟩
  · subst t
    obtain ⟨_,_,x,y,z⟩ := Pair.appInv d
    exact .reduce rfl (.app (replay l p x) y) z
  · exact (neverLam p u).elim

theorem restoreFive (r : ContextInput.Rules P e) (l : Lookup Γ 0 (B.inst (var 1)))
    (d : Recover P Γ (lam (sort e) (sh (app (both A B) (sort e))))) :
    CanType P Γ (five e) := by
  obtain ⟨_,p,_,h⟩ := d
  obtain ⟨_,_,rfl,x,k⟩ := Root.fromLam p
  cases x.fromSort
  obtain ⟨_,_,_,y,t⟩ := Repair.generation h
  obtain ⟨_,_,u,v,rule⟩ := Pair.form t
  have s := (valid u).sorts r.ax
  have j := k.sub (single (sort e))
  rw [← inst,inst_ren_succ] at j
  exact ⟨_,.abs (.wk (replayCall l j (instantiate y s)) u)
    (.prod u (.wk (instantiate v s) u) rule)⟩

def watch (e : S) (U m : Tm S) :=
  pi (pi U (sort e)) (app (var 0) (sh m))

private theorem watchType (r : ContextInput.Rules P e) (x : R P Γ m T)
    (w : R P Γ T (sort p)) : R P Γ (watch e T m) (sort e) := by
  have s := ((valid w).extend w).sorts r.ax
  have k := Has.prod w s (r.rule _)
  exact .prod k (.app (B := sort e) (.start k) (.wk x k)) (r.rule _)

private theorem dropWatch (v : Valid P .only Γ)
    (d : Recover P Γ (watch e T m)) : Recover P Γ m := by
  obtain ⟨_,r,_,h⟩ := d
  obtain ⟨_,_,rfl,_,s⟩ := r.pi_inv
  obtain ⟨_,rfl,l⟩ := ContextForce.spine s
  obtain ⟨_,z⟩ := codomain h
  obtain ⟨_,_,_,x,_⟩ := Pair.appInv z
  exact ContextForce.drop v ⟨_,l,_,x⟩

private theorem reopen (x : R P Γ A (sort p)) (d : Recover P Γ (pi A b)) :
    Recover P (A :: Γ) b := by
  obtain ⟨_,r,_,h⟩ := d
  obtain ⟨_,_,rfl,l,u⟩ := r.pi_inv
  obtain ⟨_,z⟩ := codomain h
  exact ⟨_,u,_,ContextForce.backStep x l z⟩

def expect (e : S) (A W I : Tm S) := pi A (pi W (sh (box e I)))
def test (e : S) (I f : Tm S) :=
  watch e (box e I) (lam (sort e) (sh (app f (sort e))))
def plug (e : S) (A W I : Tm S) :=
  pi (sh A) (pi (underOne W)
    (test e (sh (underOne I)) (app (app (var 2) (var 1)) (var 0))))

private theorem boxRen (e : S) (I : Tm S) (ρ : Nat → Nat) :
    (box e I).ren ρ = box e (I.ren ρ) := by
  simp only [box,PairWitness.up,ren,ren_ren]
  rfl

private theorem arrowRen (X Y : Tm S) (ρ : Nat → Nat) :
    (pi X (sh Y)).ren ρ = pi (X.ren ρ) (sh (Y.ren ρ)) := by
  simp only [sh,ren,ren_ren]
  rfl

private theorem useTest (r : ContextInput.Rules P e)
    (x : R P Γ I (sort e)) (v : R P Γ f (box e I)) :
    R P Γ (test e I f) (sort e) := by
  have s := (valid x).sorts r.ax
  have w : R P Γ (box e I) (sort e) := .prod s (.wk x s) (r.rule _)
  have h := Has.app v s
  rw [PairWitness.up,inst_ren_succ] at h
  exact watchType r (.abs (.wk h s) w) w

theorem format (r : ContextInput.Rules P e) (w : R P (A :: Γ) W (sort e))
    (i : R P (A :: Γ) I (sort e)) :
    R P Γ (expect e A W I) (sort e) ∧ R P Γ (proj A W) (pi A (pi W (sh W))) := by
  obtain ⟨_,x⟩ := ProductHead.previous w
  have s := (valid i).sorts r.ax
  have t := Has.prod s (.wk i s) (r.rule _)
  have y := Has.prod w (.wk w w) (r.rule _)
  exact ⟨.prod x (.prod w (.wk t w) (r.rule _)) (r.rule _),
    .abs (.abs (.start w) y) (.prod x y (r.rule _))⟩

theorem inside (r : ContextInput.Rules P e) (w : R P (A :: Γ) W (sort e))
    (i : R P (A :: Γ) I (sort e)) :
    R P (expect e A W I :: Γ) (plug e A W I) (sort e) := by
  obtain ⟨_,x⟩ := ProductHead.previous w
  have u := (format r w i).1
  have a := Has.wk x u
  have b := below w u
  have c := Has.wk (below i u) b
  have y := ContextInput.fresh a (Has.start u)
  change R P _ _ ((pi W (sh (box e I))).ren (under Nat.succ)) at y
  rw [arrowRen,boxRen] at y
  have g := ContextInput.fresh b y
  change R P _ _ ((box e (underOne I)).ren Nat.succ) at g
  rw [boxRen] at g
  exact .prod a (.prod b (useTest r c g) (r.rule _)) (r.rule _)

private theorem belowCancel (m t : Tm S) :
    (underOne m).sub (lift (single t)) = m := by
  rw [underOne,sub_ren]
  have e : (fun i => lift (single t) (under Nat.succ i)) = var := by
    funext i
    cases i <;> rfl
  rw [e,sub_id]

private theorem index (m : Tm S) :
    (underOne (underOne m)).inst (var 1) = sh m := by
  rw [underOne,underOne,inst,sub_ren,sub_ren,sh,ren_as_sub]
  apply congrArg (fun σ => m.sub σ)
  funext i
  cases i <;> rfl

private theorem testSub (e : S) (x f : Tm S) (σ : Nat → Tm S) :
    (test e x f).sub σ = test e (x.sub σ) (f.sub σ) := by
  simp only [test,watch,box,sh,PairWitness.up,sub,sub_ren_succ]
  rfl

theorem contracted (e : S) (A W I : Tm S) :
    (plug e A W I).inst (proj A W) =
      pi A (pi W (test e (sh I) (both (sh (sh A)) (underOne (underOne W))))) := by
  unfold plug inst
  rw [sub,← inst,sh,inst_ren_succ,sub,belowCancel,testSub,sh,sub_ren_succ,belowCancel]
  rfl

theorem recover (r : ContextInput.Rules P e) (w : R P (A :: Γ) W (sort e))
    (d : Recover P Γ ((plug e A W I).inst (proj A W))) :
    CanType P (W :: A :: Γ) (five e) := by
  obtain ⟨_,a⟩ := ProductHead.previous w
  rw [contracted] at d
  have y := dropWatch ((valid w).extend w) (reopen w (reopen a d))
  apply restoreFive r _ y
  rw [index]
  exact .zero

def raised (e : S) (A W I : Tm S) :=
  hide e (expect e A W I) (plug e A W I) (proj A W)
def start (e : S) (A W I : Tm S) :=
  app (lam (expect e A W I) (plug e A W I)) (proj A W)

theorem shift (r : ContextInput.Rules P e) (z : Failure P e (A :: Γ) W I J) :
    R P Γ (raised e A W I) (sort e) ∧ R P Γ (start e A W I) (sort e) := by
  obtain ⟨x,y⟩ := format r z.domain z.precursor
  have b := inside r z.domain z.precursor
  have s := (valid b).sorts r.ax
  have v := Has.prod x s (r.rule _)
  have p := Has.abs b v
  have q := Has.abs (.prod s (.wk b s) (r.rule _)) v
  have l : Red (expect e A W I) (pi A (pi W (sh (box e J)))) :=
    .pi .refl (.pi .refl ((PairWitness.boxRed e z.result.red).ren _))
  have u : Red (pi A (pi W (sh W))) (pi A (pi W (sh (box e J)))) :=
    .pi .refl (.pi .refl (z.expose.ren _))
  have a := Has.reduce rfl y u
  exact ⟨.app (B := sort e) (.reduce rfl q (.pi l .refl)) a,
    .app (B := sort e) (.reduce rfl p (.pi l .refl)) a⟩

/-- Remove the newest entry of the prefix. All type-level redexes
    in older declarations may remain. No sort is added. -/
theorem compress (r : ContextInput.Rules P e) (z : Failure P e (A :: Γ) W I J) :
    Failure P e Γ (raised e A W I) (start e A W I)
      ((plug e A W I).inst (proj A W)) := by
  obtain ⟨w,i⟩ := shift r z
  refine ⟨w,i,.beta,(PairWitness.root _ _ _ _).red,?_⟩
  intro c
  exact z.bad (recover r z.domain
    (SortArgument.extract r w (.cons (PairWitness.root _ _ _ _) .nil) c))

theorem close (r : ContextInput.Rules P e) (z : Failure P e Γ W I J) :
    ∃ X Y Z, Failure P e [] X Y Z := by
  induction Γ generalizing W I J with
  | nil => exact ⟨_,_,_,z⟩
  | cons _ _ ih => exact ih (compress r z)

theorem closedFailure (r : ContextInput.Rules P e) (h : ¬ SortArgument.Small P e) :
    ∃ X Y Z, Failure P e [] X Y Z := by
  obtain ⟨_,_,_,_,u⟩ := FixedRegularity.first h
  exact close r u

open Universal (Ω)
open FixedRegularity (target newD)

private theorem star : ContextInput.Rules Delay.P () := ⟨trivial,fun _ => trivial⟩

def OneDecl (P : Spec S) (e : S) :=
  ∀ {W}, R P [] W (sort e) → CanType P [W] (call e) → CanType P [W] (five e)

theorem OneDecl.sufficient (r : ContextInput.Rules P e) (h : OneDecl P e) :
    SortArgument.Small P e := by
  apply Classical.byContradiction
  intro n
  obtain ⟨_,_,_,z⟩ := closedFailure r n
  exact z.bad (h z.domain ⟨_,SortArgument.applyAtSort r z.domain z.expose⟩)

theorem oneUniversal : (∀ (I : Type v) (H : Spec I), EP H) ↔ OneDecl Ω none :=
  ⟨fun h => fun w y => SortArgument.criterion.mp h w y,
   fun t => SortArgument.smallCriterion.mpr (t.sufficient ContextForce.rules)⟩

theorem oneSingle : EP Delay.P ↔ OneDecl Delay.P () :=
  ⟨fun h => fun w y => SortArgument.single.mp h w y,
   fun t => SortArgument.singleSmall.mpr (t.sufficient star)⟩

def Triple (P : Spec S) (e : S) :=
  ∀ ⦃g k h⦄, R P [h,k,g] (call e) (target e) → CanType P [h,k,g] (target e)

def Principal (P : Spec S) (e : S) :=
  ∀ ⦃g k h⦄, (∀ T, R P [h,k,g] (call e) T ↔ T = target e) →
    CanType P [h,k,g] (target e)

theorem Triple.principal (h : Triple P e) : Principal P e :=
  fun _ _ _ a => h ((a _).mpr rfl)

theorem Principal.sufficient (r : ContextInput.Rules P e) (t : Principal P e) :
    SortArgument.Small P e := by
  apply Classical.byContradiction
  intro n
  obtain ⟨W,I,_,f⟩ := closedFailure r n
  obtain ⟨z,b⟩ := f.grow r
  have p := t (g := W) (k := checker e (sh I)) (h := newD e (sh (sh I)))
    (fun _ => z.principal r)
  exact b ⟨_,(z.targetIff r).mp p⟩

theorem tripleUniversal : (∀ (I : Type v) (H : Spec I), EP H) ↔ Triple Ω none :=
  ⟨fun h => fun _ _ _ d => FixedRegularity.fixedUniversal.mp h d,
   fun t => SortArgument.smallCriterion.mpr (t.principal.sufficient ContextForce.rules)⟩

theorem tripleSingle : EP Delay.P ↔ Triple Delay.P () :=
  ⟨fun h => fun _ _ _ d => FixedRegularity.fixedSingle.mp h d,
   fun t => SortArgument.singleSmall.mpr (t.principal.sufficient star)⟩

theorem principalUniversal : (∀ (I : Type v) (H : Spec I), EP H) ↔ Principal Ω none :=
  ⟨fun h => (tripleUniversal.mp h).principal,
   fun t => SortArgument.smallCriterion.mpr (t.sufficient ContextForce.rules)⟩

theorem principalSingle : EP Delay.P ↔ Principal Delay.P () :=
  ⟨fun h => (tripleSingle.mp h).principal,
   fun t => SortArgument.singleSmall.mpr (t.sufficient star)⟩

/-- The judgment cannot even occur with a shorter context. -/
theorem length (d : R P Γ (call e) (target e)) : 3 ≤ Γ.length := by
  obtain ⟨_,x⟩ := Pair.appSort d
  apply Classical.byContradiction
  intro h
  have k := NormalTelescope.scope x var (fun i => if i = 2 then sort e else var i)
    (by intro i hi; rw [if_neg (by omega)])
  cases k

/-- Grow the closed example by two variables and remove one. This
    ensures that the last use of compression is always available. -/
theorem lengthOneFailure (r : ContextInput.Rules P e) (n : ¬ SortArgument.Small P e) :
    ∃ A W I J, Failure P e [A] W I J := by
  obtain ⟨_,_,_,f⟩ := closedFailure r n
  exact ⟨_,_,_,_,compress r (f.next r)⟩

def projected (e : S) (A W I : Tm S) :=
  (plug e A W I).inst (proj A W)

def mate (e : S) (A W I : Tm S) := box e (start e A W I)

theorem arms (e : S) (A W I : Tm S) :
    One (raised e A W I) (box e (projected e A W I)) ∧
    One (mate e A W I) (box e (projected e A W I)) := by
  constructor
  · rw [projected,← PairWitness.openBox]
    exact .beta
  · exact .cod (NormalPair.rename (.beta (A := expect e A W I)
      (b := plug e A W I) (a := proj A W)) Nat.succ)

theorem forceProduct (l : Red (raised e A W I) (pi X Y))
    (x : CanType P Γ (pi X Y)) : Recover P Γ (projected e A W I) := by
  have h : TwinStream.Head (raised e A W I) (box e (projected e A W I)) :=
    .cons (PairWitness.root _ _ _ _) .nil
  obtain ⟨_,_,eq,_,u⟩ := (h.factor l).pi_inv
  cases eq
  obtain ⟨_,t⟩ := x
  obtain ⟨_,s⟩ := codomain t
  obtain ⟨_,a⟩ := ProductHead.previous s
  exact ContextForce.drop (valid a) ⟨_,u,_,s⟩

def Meet (P : Spec S) (X Y : Tm S) :=
  ∃ Z, Red X Z ∧ Red Y Z ∧ CanType P [] Z

theorem noProduct (r : ContextInput.Rules P e) (z : Failure P e [A] W I J)
    {X Y} (p : Red (raised e A W I) (pi X Y)) :
    ¬ CanType P [] (pi X Y) := fun x => z.bad (recover r z.domain (forceProduct p x))

theorem noMeet (r : ContextInput.Rules P e) (z : Failure P e [A] W I J) :
    ¬ Meet P (raised e A W I) (mate e A W I) := by
  rintro ⟨_,h,k,x⟩
  obtain ⟨_,_,rfl,_,_⟩ := k.pi_inv
  exact noProduct r z h x

theorem mateType (r : ContextInput.Rules P e) (i : R P Γ (start e A W I) (sort e)) :
    R P Γ (mate e A W I) (sort e) := by
  have s := (valid i).sorts r.ax
  exact .prod s (.wk i s) (r.rule _)

/-- Only R typing of the closed projection call is required. -/
def Projection (P : Spec S) (e : S) :=
  ∀ ⦃A W I⦄, R P [] (start e A W I) (sort e) → Recover P [] (projected e A W I)

theorem Projection.sufficient (r : ContextInput.Rules P e) (t : Projection P e) :
    SortArgument.Small P e := by
  apply Classical.byContradiction
  intro n
  obtain ⟨_,_,_,_,z⟩ := lengthOneFailure r n
  exact z.bad (recover r z.domain (t (shift r z).2))

theorem projectionUniversal : (∀ (I : Type v) (H : Spec I), EP H) ↔ Projection Ω none :=
  ⟨fun h => fun _ _ _ x => HeadCall.universal.mp h x,
   fun t => SortArgument.smallCriterion.mpr (t.sufficient ContextForce.rules)⟩

theorem projectionSingle : EP Delay.P ↔ Projection Delay.P () :=
  ⟨fun h => fun _ _ _ x => HeadCall.single.mp h x,
   fun t => SortArgument.singleSmall.mpr (t.sufficient star)⟩

/-- This test allows any common reduct and does not ask for its sort. -/
def Siblings (P : Spec S) (e : S) :=
  ∀ ⦃A W I⦄, R P [] (raised e A W I) (sort e) → R P [] (mate e A W I) (sort e) →
    Meet P (raised e A W I) (mate e A W I)

theorem Siblings.ofEP (h : EP P) : Siblings P e := by
  intro A W I x _
  obtain ⟨l,k⟩ := arms e A W I
  have t := Subject.reduction (Subject.sound x) l.red
  exact ⟨_,l.red,k.red,_,Repair.exactSort (Repair.drop (h _ _ _ t))⟩

theorem Siblings.sufficient (r : ContextInput.Rules P e) (t : Siblings P e) :
    SortArgument.Small P e := by
  apply Classical.byContradiction
  intro n
  obtain ⟨_,_,_,_,z⟩ := lengthOneFailure r n
  obtain ⟨w,i⟩ := shift r z
  exact noMeet r z (t w (mateType r i))

theorem siblingsUniversal : (∀ (I : Type v) (H : Spec I), EP H) ↔ Siblings Ω none :=
  ⟨fun h => Siblings.ofEP (HeadCall.fixed.mpr (HeadCall.universal.mp h)),
   fun t => SortArgument.smallCriterion.mpr (t.sufficient ContextForce.rules)⟩

theorem siblingsSingle : EP Delay.P ↔ Siblings Delay.P () :=
  ⟨Siblings.ofEP,fun t => SortArgument.singleSmall.mpr (t.sufficient star)⟩

/-- A single declaration also suffices if one only assumes ordinary
    typing of the lambda. No separate validity premise is required. -/
def Ordinary (P : Spec S) (e : S) :=
  ∀ ⦃W T⦄, D P [W] (five e) T → CanType P [W] (five e)

theorem Ordinary.ofEP (h : EP P) : Ordinary P e := by
  intro W T d
  obtain ⟨_,_,x⟩ := Repair.drop (h _ _ _ d)
  exact ⟨_,x⟩

theorem Ordinary.one (r : ContextInput.Rules P e) (out : ∀ {s t}, P.rule s t e → t = e)
    (only : ∀ {s}, P.ax e s → s = e) (h : Ordinary P e) : OneDecl P e := by
  intro W w c
  obtain ⟨B,p⟩ := SortArgument.expose only c
  have m := SortArgument.applyAtSort r w p
  cases Uniqueness.view (Subject.reduction (Subject.sound w) p) with
  | prod _ b j a =>
    cases Uniqueness.sortEq a
    cases out j
    have u := (valid (Subject.sound w)).sorts r.ax
    have s := (valid (Subject.sound m)).sorts r.ax
    exact h (.abs (.wk (Subject.sound m) s)
      (.prod s (.wk (.wk (instantiate b u) (Subject.sound w)) s) (r.rule _)))

theorem ordinaryUniversal : (∀ (I : Type v) (H : Spec I), EP H) ↔ Ordinary Ω none :=
  ⟨fun h => Ordinary.ofEP (HeadCall.fixed.mpr (HeadCall.universal.mp h)),
   fun t => oneUniversal.mpr (t.one ContextForce.rules
     (fun j => (DisjointProduct.ruleFresh j).mpr rfl) (by rintro (_|_) a; rfl; cases a))⟩

theorem ordinarySingle : EP Delay.P ↔ Ordinary Delay.P () :=
  ⟨Ordinary.ofEP,fun t => oneSingle.mpr (t.one star (fun _ => rfl) (fun _ => rfl))⟩

/-- The successful three-variable judgment is inhabited even with
    a strict mismatch between annotation and argument assignment. -/
theorem control (r : ContextInput.Rules P e) :
    ∃ g k h, (∀ T, R P [h,k,g] (call e) T ↔ T = target e) ∧
      R P [h,k,g] (target e) (sort e) := by
  have s : R P [] (sort e) (sort e) := .ax r.ax
  have d := NormalIdentity.identity r s s .refl
  have w : R P [] (box e (sort e)) (sort e) := .prod s (.wk s s) (r.rule _)
  have i := Has.wk d w
  have a := Has.wk s w
  have p := Has.prod a (.wk i a) (r.rule _)
  have k := Has.prod p (.wk a p) (r.rule _)
  have z : FixedRegularity.Site P e
      (FixedRegularity.extendBy e [] (box e (sort e)) (NormalIdentity.wrap (sort e) (sort e)))
      (NormalIdentity.wrap (sort e) (sort e)) (sort e) :=
    ⟨.wk i k,.start k,.wk (.app (B := sort e) (.start w) a) k,
      .beta (b := var 0) (a := sort e)⟩
  have u := (valid z.ty).sorts r.ax
  have t : R P _ (var 0) (checker e (sort e)) :=
    .reduce rfl z.expect (FixedRegularity.checkStep e z.step).red
  have v := Has.app (B := sort e) t (.abs (.wk z.feed u) (.prod u (.wk u u) (r.rule _)))
  exact ⟨_,_,_,fun _ => z.principal r,.wk v (z.typed r).2.1⟩

end FrontierResearch.ShortContext
