import ShortContext

/-! One free variable for a fixed normal application and its fixed
    unique normal assignment. All the unbounded syntax goes into
    its closed declaration. -/
namespace FrontierResearch.ShortContext.Pack
open Tm Regular
open ContextStep (sh)
open NormalIdentity (checker seven)
open HeadCall (CanType Recover)
open ExtraArgument.Fixed (NF)
open PairWitness (box nodes)
open TwinStream (Head)
open Universal (Ω)
universe u v
variable {S : Type u} {P : Spec S} {e p : S} {Γ : List (Tm S)}
  {W I J G X Y Z A B T U L f a b c m : Tm S}

def sel (e : S) := pi (sort e) (pi (sort e) (pi (sort e) (sort e)))
def pick (e : S) (i : Nat) := lam (sort e) (lam (sort e) (lam (sort e) (var i)))
def use (e : S) (i : Nat) := app (var 0) (pick e i)
def input (e : S) := app (app (use e 0) (use e 2)) (use e 1)
def ask (e : S) := app (use e 2) (sort e)
def output (e : S) := app (use e 1) (lam (sort e) (sh (ask e)))
def branch (e : S) (I : Tm S) := pi (box e I) (pi (sh (checker e I)) (seven e))
def all (f a b c : Tm S) := app (app (app f a) b) c
def bundle (e : S) (X Y Z : Tm S) := pi (sel e) (all (var 0) (sh X) (sh Y) (sh Z))
def decl (e : S) (W I : Tm S) := bundle e W (checker e I) (branch e I)

theorem normalUse (e : S) (i : Nat) : NF (use e i) :=
  .app .var (.lam .sort (.lam .sort (.lam .sort .var))) (by intro _ _ h; cases h)

theorem normalAsk (e : S) : NF (ask e) :=
  .app (normalUse e 2) .sort (by intro _ _ h; cases h)

theorem fixed (e : S) :
    NF (input e) ∧ NF (output e) ∧ nodes (input e) = 29 ∧ nodes (output e) = 23 :=
  ⟨.app (.app (normalUse e 0) (normalUse e 2) (by intro _ _ h; cases h)) (normalUse e 1)
    (by intro _ _ h; cases h),
   .app (normalUse e 1) (.lam .sort ((normalAsk e).ren _)) (by intro _ _ h; cases h),rfl,rfl⟩

private theorem arrows (r : ContextInput.Rules P e) (s : R P Γ (sort e) (sort e)) :
    R P Γ (sel e) (sort e) := by
  have a := Has.wk s s
  have b := Has.wk a a
  exact .prod s (.prod a (.prod b (.wk b b) (r.rule _)) (r.rule _)) (r.rule _)

theorem choices (r : ContextInput.Rules P e) (v : Valid P .only Γ)
    {i : Nat} (l : i < 3) : R P Γ (pick e i) (sel e) := by
  have s := v.sorts r.ax
  have a := Has.wk s s
  have b := Has.wk a a
  have d := ((v.extend s).extend a).extend b
  refine .abs (.abs (.abs ?_ (.prod b (.wk b b) (r.rule _)))
    (.prod a (.prod b (.wk b b) (r.rule _)) (r.rule _))) (arrows r s)
  have k : Lookup (sort e :: sort e :: sort e :: Γ) i (sort e) := by
    match i with
    | 0 => exact .zero (A := sort e)
    | 1 => exact .succ (.zero (A := sort e))
    | 2 => exact .succ (.succ (.zero (A := sort e)))
    | _+3 => omega
  exact d.vars k

theorem package (r : ContextInput.Rules P e) (x : R P Γ X (sort e))
    (y : R P Γ Y (sort e)) (z : R P Γ Z (sort e)) : R P Γ (bundle e X Y Z) (sort e) := by
  have s := arrows r ((valid x).sorts r.ax)
  have f : R P (sel e :: Γ) (var 0) (sel e) := .start s
  have a := Has.app (B := pi (sort e) (pi (sort e) (sort e))) f (.wk x s)
  have b := Has.app (B := pi (sort e) (sort e)) a (.wk y s)
  exact .prod s (.app (B := sort e) b (.wk z s)) (r.rule _)

theorem first (e : S) (A B C : Tm S) : Head (all (pick e 2) A B C) A := by
  refine .cons (.left (.left .root)) (.cons (.left .root) (.cons .root ?_))
  change Head (((sh (sh A)).sub (lift (single B))).inst C) A
  unfold sh
  rw [sub_ren_succ,← inst,inst_ren_succ,inst_ren_succ]
  exact .nil

theorem second (e : S) (A B C : Tm S) : Head (all (pick e 1) A B C) B := by
  refine .cons (.left (.left .root)) (.cons (.left .root) (.cons .root ?_))
  change Head ((sh B).inst C) B
  rw [sh,inst_ren_succ]
  exact .nil

theorem third (e : S) (A B C : Tm S) : Head (all (pick e 0) A B C) C :=
  .cons (.left (.left .root)) (.cons (.left .root) (.cons .root .nil))

private theorem into (e : S) (X Y Z : Tm S) :
    sh (bundle e X Y Z) = bundle e (sh X) (sh Y) (sh Z) := by
  simp only [sh,bundle,all,sel,ren,ren_ren]
  rfl

private theorem choose (X Y Z a : Tm S) :
    (all (var 0) (sh X) (sh Y) (sh Z)).inst a = all a X Y Z := by
  unfold all inst sh
  have h (b : Tm S) : (b.ren Nat.succ).sub (single a) = b := inst_ren_succ _ _
  simp only [sub,h]
  rfl

theorem applyBundle (r : ContextInput.Rules P e) (d : R P Γ (bundle e X Y Z) (sort e))
    {i : Nat} (l : i < 3) :
    R P (bundle e X Y Z :: Γ) (use e i) (all (pick e i) (sh X) (sh Y) (sh Z)) := by
  have h : R P _ (var 0) (sh (bundle e X Y Z)) := Has.start d
  rw [into] at h
  rw [← choose]
  exact .app h (choices r ((valid d).extend d) l)

theorem readBundle {i : Nat} (d : R P (bundle e X Y Z :: Γ) (use e i) T) :
    Red (all (pick e i) (sh X) (sh Y) (sh Z)) T := by
  obtain ⟨_,_,f,_,k⟩ := Pair.appInv d
  have p : Red (sh (bundle e X Y Z)) _ := Pair.varInv f .zero
  rw [into] at p
  obtain ⟨_,_,eq,_,u⟩ := p.pi_inv
  cases eq
  rw [← choose]
  exact (u.sub _).trans k

theorem bound (d : R P Γ (app f a) T) (h : Head X (pi A B))
    (l : ∀ {U}, R P Γ f U → Red X U) : Red (B.inst a) T := by
  obtain ⟨_,_,x,_,k⟩ := Pair.appInv d
  obtain ⟨_,_,eq,_,u⟩ := (h.factor (l x)).pi_inv
  cases eq
  exact (u.sub _).trans k

theorem wellFormed (r : ContextInput.Rules P e) (w : R P Γ W (sort e))
    (i : R P Γ I (sort e)) : R P Γ (decl e W I) (sort e) := by
  have s := (valid i).sorts r.ax
  have v : R P Γ (box e I) (sort e) := .prod s (.wk i s) (r.rule _)
  have k : R P Γ (checker e I) (sort e) := .prod v (.wk s v) (r.rule _)
  have eq : sh (box e I) = box e (sh I) := by
    simp only [sh,box,PairWitness.up,ren,ren_ren]
    rfl
  have y := SortArgument.applyAtSort r v (B := sh I) .refl
  rw [sh,inst_ren_succ] at y
  have t := Has.wk s v
  have u : R P (box e I :: Γ) (SortArgument.five e) (sh (box e I)) := by
    rw [eq]
    exact .abs (.wk y t) (eq ▸ (show R P _ (sh (box e I)) (sort e) from .wk v v))
  have z := Has.wk k v
  exact package r w k (.prod v (.prod z
    (.app (B := sort e) (.start z) (.wk u z)) (r.rule _)) (r.rule _))

theorem leftShape (e : S) (I : Tm S) :
    sh (branch e I) = pi (sh (box e I)) (pi (sh (sh (checker e I))) (seven e)) := by
  simp only [sh,branch,ren,ren_ren]
  rfl

theorem applyLeft (e : S) (I a : Tm S) :
    (pi (sh (sh (checker e I))) (seven e)).inst a =
      pi (sh (checker e I)) (app (var 0) (lam (sort e) (sh (sh (app a (sort e)))))) := by
  rw [inst,sub,← inst,sh,inst_ren_succ]
  rfl

theorem applyRight (e : S) :
    (app (var 0) (lam (sort e) (sh (sh (app (use e 2) (sort e)))))).inst (use e 1) =
      output e := rfl

/-- The application is legal at the common reduct of the requested
    first domain and the actual first assignment. -/
theorem assigned (r : ContextInput.Rules P e) (d : R P Γ (decl e W I) (sort e))
    (x : Red W (box e J)) (y : Red I J) :
    R P (decl e W I :: Γ) (input e) (output e) := by
  have a := Has.reduce rfl (applyBundle r d (i := 2) (by decide)) (first _ _ _ _).red
  have b := Has.reduce rfl (applyBundle r d (i := 1) (by decide)) (second _ _ _ _).red
  have c := Has.reduce rfl (applyBundle r d (i := 0) (by decide)) (third _ _ _ _).red
  rw [leftShape] at c
  have t := Has.app (.reduce rfl c (.pi ((PairWitness.boxRed e y).ren Nat.succ) .refl))
    (.reduce rfl a (x.ren Nat.succ))
  rw [applyLeft] at t
  exact .app t b

theorem unique (d : R P (decl e W I :: Γ) (input e) T) : T = output e := by
  have h := third e (sh W) (sh (checker e I)) (sh (branch e I))
  rw [leftShape] at h
  have l : ∀ {U}, R P (decl e W I :: Γ) (app (use e 0) (use e 2)) U →
      Red (pi (sh (checker e I))
        (app (var 0) (lam (sort e) (sh (sh (app (use e 2) (sort e))))))) U := by
    intro U y
    have k := bound y h (fun z => by have q := readBundle z; rw [leftShape] at q; exact q)
    rw [applyLeft] at k
    exact k
  have t := bound d .nil l
  rw [applyRight] at t
  exact (fixed e).2.1.frozen t

theorem recover (r : ContextInput.Rules P e) (d : R P Γ (decl e W I) (sort e))
    (h : Head W (box e J)) (u : CanType P (decl e W I :: Γ) (output e)) :
    Recover P Γ J := by
  obtain ⟨_,v⟩ := u
  obtain ⟨_,_,_,z,_⟩ := Pair.appInv v
  obtain ⟨_,_,_,l,a,b⟩ := ContextForce.sortedBody (m := ask e) r.ax ⟨_,.refl,_,z⟩
  cases (normalAsk e).frozen l
  have k := (first e (sh W) (sh (checker e I)) (sh (branch e I))).trans (h.ren Nat.succ)
  have p := bound a k (fun y => readBundle y)
  unfold PairWitness.up at p
  have eq := ren_inst (J.ren Nat.succ) (sort e) Nat.succ
  rw [inst_ren_succ] at eq
  rw [ren] at eq
  rw [← eq] at p
  exact ContextForce.drop (valid d) ⟨_,p,_,b⟩

def Test (P : Spec S) (e : S) :=
  ∀ ⦃G⦄, R P [G] (input e) (output e) → CanType P [G] (output e)

/-- The outer product and the fixed neutral head of its codomain
    can be required. The three payloads are individually sorted. -/
def Restricted (P : Spec S) (e : S) :=
  ∀ ⦃W I⦄, R P [] W (sort e) → R P [] I (sort e) →
    (∀ T, R P [decl e W I] (input e) T ↔ T = output e) →
    CanType P [decl e W I] (output e)

theorem Test.ofEP (h : EP P) : Test P e := by
  intro G x
  obtain ⟨_,d⟩ := Pair.appSort x
  exact ⟨_,Repair.exactSort (Repair.drop (h _ _ _ d))⟩

theorem Test.restrict (h : Test P e) : Restricted P e :=
  fun _ _ _ _ a => h ((a _).mpr rfl)

theorem Restricted.sufficient (r : ContextInput.Rules P e) (t : Restricted P e) :
    SortArgument.Small P e := by
  apply Classical.byContradiction
  intro n
  obtain ⟨A,W,I,_,z⟩ := lengthOneFailure r n
  obtain ⟨w,i⟩ := shift r z
  have d := wellFormed r w i
  have u : Head (raised e A W I) (box e (projected e A W I)) :=
    .cons (PairWitness.root _ _ _ _) .nil
  have c := t w i (fun _ => ⟨unique,by rintro rfl; exact assigned r d u.red .beta⟩)
  exact z.bad (ShortContext.recover r z.domain (recover r d u c))

private theorem star : ContextInput.Rules Delay.P () := ⟨trivial,fun _ => trivial⟩

theorem universal : (∀ (I : Type v) (H : Spec I), EP H) ↔ Test Ω none :=
  ⟨fun h => Test.ofEP (HeadCall.fixed.mpr (HeadCall.universal.mp h)),
   fun t => SortArgument.smallCriterion.mpr (t.restrict.sufficient ContextForce.rules)⟩

theorem single : EP Delay.P ↔ Test Delay.P () :=
  ⟨Test.ofEP,fun t => SortArgument.singleSmall.mpr (t.restrict.sufficient star)⟩

theorem restrictedUniversal : (∀ (I : Type v) (H : Spec I), EP H) ↔ Restricted Ω none :=
  ⟨fun h => (universal.mp h).restrict,
   fun t => SortArgument.smallCriterion.mpr (t.sufficient ContextForce.rules)⟩

theorem restrictedSingle : EP Delay.P ↔ Restricted Delay.P () :=
  ⟨fun h => (single.mp h).restrict,
   fun t => SortArgument.singleSmall.mpr (t.sufficient star)⟩

/-- A positive control with all three branches and the unique assignment. -/
theorem control (r : ContextInput.Rules P e) :
    ∃ W I, R P [] W (sort e) ∧ R P [] I (sort e) ∧
      (∀ T, R P [decl e W I] (input e) T ↔ T = output e) ∧
      R P [decl e W I] (output e) (sort e) := by
  have s : R P [] (sort e) (sort e) := .ax r.ax
  have w : R P [] (box e (sort e)) (sort e) := .prod s (.wk s s) (r.rule _)
  have d := wellFormed r w s
  have a := Has.reduce rfl (applyBundle r d (i := 2) (by decide)) (first _ _ _ _).red
  have b := Has.reduce rfl (applyBundle r d (i := 1) (by decide)) (second _ _ _ _).red
  have t := Has.wk s d
  have j := Has.app (B := sort e) a t
  refine ⟨_,_,w,s,fun _ => ⟨unique,?_⟩,?_⟩
  · rintro rfl
    exact assigned r d (J := sort e) .refl .refl
  · exact .app (B := sort e) b (.abs (.wk j t) (.wk w d))

private theorem headLam (d : D P [] m (pi A B)) (h : NF m) :
    ∃ X y, m = lam X y := by
  have apart {s : S} {u v : Tm S} (l : Conv (sort s) (pi u v)) : False := by
    obtain ⟨_,p,q⟩ := l.join
    obtain ⟨_,_,rfl,_,_⟩ := q.pi_inv
    cases p.fromSort
  induction h generalizing A B with
  | var => cases Uniqueness.view d with | varAt l _ => cases l
  | sort => cases Uniqueness.view d with | ax _ c => exact (apart c).elim
  | pi => cases Uniqueness.view d with | prod _ _ _ c => exact (apart c).elim
  | lam => exact ⟨_,_,rfl⟩
  | app _ _ n j _ =>
    cases Uniqueness.view d with
    | app x _ _ => obtain ⟨_,_,k⟩ := j x; exact (n k).elim

theorem noClosedApp (x : D P [] (app f a) T) (h : NF (app f a)) : False := by
  cases h with
  | app p _ n =>
    cases Uniqueness.view x with
    | app d _ _ => obtain ⟨_,_,k⟩ := headLam d p; exact n k

/-- In ★ this lower bound on context length holds for every normal
    subject with a unique assignment lacking every R type. -/
theorem atLeastOne {Δ : List (Tm Unit)} {m t : Tm Unit} (h : NF m)
    (a : ∀ T, R Delay.P Δ m T ↔ T = t) (b : ¬ CanType Delay.P Δ t) :
    1 ≤ Δ.length := by
  cases Δ with
  | cons => exact Nat.succ_pos _
  | nil =>
    have d := (a _).mpr rfl
    have k : SortArgument.nonApp m := by
      cases m with
      | app => exact (noClosedApp (Subject.sound d) h).elim
      | _ => trivial
    obtain ⟨_,u,v⟩ := SortArgument.sorted k d
    cases (a _).mp u
    exact (b ⟨_,v⟩).elim

end FrontierResearch.ShortContext.Pack
