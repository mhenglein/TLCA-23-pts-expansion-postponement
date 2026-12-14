import FrontierResearch.PairWitness.Stages
import FrontierResearch.LambdaInputCriterion
import FrontierResearch.NormalTelescope

/-! Cofinal R sortings of all stages of the C018 loop.
The powers below count shifts in the actual annotations. -/
namespace FrontierResearch.LoopCofinal
open Tm Regular Loop DemandTest
open Delay (P advance)
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
open HeadCall (CanType)

variable {Γ : List Term} {a b m n t f X Y B : Term}

/-- Repeated d on an element of U in the notation of C018. -/
def iter : Nat → Term → Term
  | 0, x => x
  | k+1, x => shift (iter k x)

/-- Repeated precomposition with d. -/
def post : Nat → Term → Term
  | 0, p => p
  | k+1, p => plus (post k p)

theorem itRight (k : Nat) (x : Term) : iter k (shift x) = iter (k+1) x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg shift ih

theorem postRight (k : Nat) (x : Term) : post k (plus x) = post (k+1) x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg plus ih

theorem itRen (k : Nat) (x : Term) (ρ : Nat → Nat) :
    (iter k x).ren ρ = iter k (x.ren ρ) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg shift ih

theorem postRen (k : Nat) (p : Term) (ρ : Nat → Nat) :
    (post k p).ren ρ = post k (p.ren ρ) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    change lam U (app ((sh (post k p)).ren (under ρ)) (shift (var 0))) = plus _
    rw [show (sh (post k p)).ren (under ρ) = sh ((post k p).ren ρ) by
      simp only [sh, ren_ren]; rfl, ih]
    rfl

theorem applyPost (k : Nat) (p x : Term) :
    Red (app (post k p) x) (app p (iter k x)) := by
  induction k generalizing x with
  | zero => exact .refl
  | succ k ih =>
    apply Red.trans .beta
    change Red (app ((sh (post k p)).inst x) (shift x)) _
    rw [sh, inst_ren_succ, ← itRight]
    exact ih _

theorem sigmaIter (k : Nat) (x p : Term) :
    Red (app (sigma (iter k x)) p) (app (sigma x) (post k p)) := by
  induction k generalizing p with
  | zero => exact .refl
  | succ k ih =>
    rw [← postRight]
    refine Red.trans ?_ (ih (plus p))
    apply Red.trans (.app (.app (.app .beta .refl) .refl) .refl)
    apply Red.trans (.app (.app .beta .refl) .refl)
    apply Red.trans (.app .beta .refl)
    apply Red.trans .beta
    simp only [inst, sub, lift, single, ren, sub_ren, sub_sub]
    change Red (app ((sigma (iter k x)).sub var) (plus p)) _
    rw [sub_id]
    exact .refl

/-- The given type is kept literally. The subject has some normal
    reduct with that R typing in the unchanged context. -/
def Good (Γ : List Term) (t A : Term) :=
  ∃ w, Red t w ∧ NF w ∧ R P Γ w A

theorem Good.before (r : Red t a) (g : Good Γ a B) : Good Γ t B := by
  obtain ⟨w,l,n,u⟩ := g
  exact ⟨w,r.trans l,n,u⟩

theorem useArr (x : R P Γ f (arr X Y)) (y : R P Γ a X) :
    R P Γ (app f a) Y := by
  have z := Has.app x y
  rwa [inst_ren_succ] at z

theorem arrow (x : R P Γ X s) (y : R P Γ Y s) :
    R P Γ (arr X Y) s :=
  .prod x (.wk y x) trivial

theorem universeR (v : Valid P .only Γ) : R P Γ U s :=
  NormalTelescope.anywhere (Certify.certificate (k := 22) rfl : R P [] U s) v

theorem sigmaR (x : R P Γ a U) : R P Γ (sigma a) (pow (pow U)) := by
  have l : R P Γ tau (arr (pow (pow U)) U) :=
    NormalTelescope.anywhere (Certify.sound (k := 25)
      ⟨fun h => .ax h, fun h => by cases h⟩ rfl : R P [] tau (arr (pow (pow U)) U)) (valid x)
  exact useArr (.app (A := s) (B := arr (arr (pow (pow (var 0))) (var 0)) (pow (pow (var 0))))
    x (universeR (valid x))) l


/- A shifted argument traverses the consumer. We will only need
   variables in the three displayed positions. -/
def algebra (X : Term) := arr (pow (pow X)) X
def spine (k z i j : Nat) :=
  app (app (iter k (var z)) (var i)) (var j)
def leg (k i j p : Nat) : Term :=
  lam U (app (var (p+1)) (app (var (j+1)) (spine k 0 (i+1) (j+1))))
def branch (k z i j : Nat) :=
  lam (pow (var i)) (app (sigma (var (z+1))) (leg k (i+1) (j+1) 0))

theorem postLeg (k i j p : Nat) :
    Red (post k (leg 0 i j p)) (leg k i j p) := by
  cases k with
  | zero => exact .refl
  | succ k =>
    apply Red.lam .refl
    rw [postRen]
    apply Red.trans (applyPost _ _ _)
    rw [itRight]
    apply Red.trans .beta
    exact .refl

theorem branchPath (k z i j : Nat) :
    Red (lam (pow (var i)) (app (sigma (iter k (var (z+1)))) (leg 0 (i+1) (j+1) 0)))
       (branch k z i j) :=
  .lam .refl ((sigmaIter _ _ _).trans (.app .refl (postLeg _ _ _ _)))

theorem unfoldShift (k z : Nat) :
    Red (iter (k+1) (var z)) (lam s (lam (algebra (var 0)) (branch k (z+2) 1 0))) := by
  apply Red.trans .beta
  change Red (lam s (lam (algebra (var 0)) (lam (pow (var 1))
    (app (sigma (sh (sh (sh (iter k (var z)))))) (leg 0 2 1 0))))) _
  simp only [sh, itRen]
  exact .lam .refl (.lam .refl (branchPath _ _ _ _))

theorem unfoldSpine (k z i j : Nat) : Red (spine (k+1) z i j) (branch k z i j) := by
  apply Red.trans (.app (.app .beta .refl) .refl)
  apply Red.trans (.app .beta .refl)
  apply Red.trans .beta
  simp only [inst, sub, lift, single, ren, sub_sub, sub_ren]
  change Red (lam (pow (var i)) (app (sigma ((iter k (var z)).sub (fun n => var (n+1))))
    (leg 0 (i+1) (j+1) 0))) _
  rw [← ren_as_sub _ Nat.succ, itRen]
  exact branchPath _ _ _ _

private theorem theory (v : Valid P .only Γ) : R P Γ s s := v.sorts trivial

private theorem ofPow (x : R P Γ X s) : R P Γ (pow X) s :=
  arrow x (theory (valid x))

private theorem axNF : NF U := by
  repeat' first | apply NF.pi | exact NF.sort | exact NF.var

private theorem tauNF : NF tau := by
  repeat' first | exact axNF | apply NF.pi | apply NF.lam | exact NF.sort | exact NF.var | apply NF.app | (intro _ _ e; cases e)

private theorem applyNF {i : Nat} (h : NF a) : NF (app (var i) a) :=
  .app .var h (by intro _ _ e; cases e)
private theorem appliedNF {g x : Term} (h : NF (app g x)) (l : NF a) :
    NF (app (app g x) a) := .app h l (by intro _ _ e; cases e)
private theorem sgNF (i : Nat) : NF (sigma (var i)) :=
  appliedNF (applyNF axNF) tauNF
private theorem powNF (h : NF a) : NF (pow a) := .pi h .sort

private theorem vNF {i : Nat} (v : R P Γ (var i) X) : Good Γ (var i) X :=
  ⟨_,.refl,.var,v⟩

theorem absGood (x : R P Γ X s) (nx : NF X) (y : R P (X :: Γ) Y s)
    (q : Good (X :: Γ) b Y) : Good Γ (lam X b) (pi X Y) := by
  obtain ⟨w,r,n,t⟩ := q
  exact ⟨_,.lam .refl r,.lam nx n,.abs (s := ()) t (.prod x y trivial)⟩

theorem appGood {i : Nat} (v : R P Γ (var i) (arr X Y)) (q : Good Γ b X) :
    Good Γ (app (var i) b) Y := by
  obtain ⟨w,r,n,t⟩ := q
  exact ⟨_,.app .refl r,applyNF n,useArr v t⟩

theorem sigGood {i : Nat} (v : R P Γ (var i) U) (q : Good Γ b (pow U)) :
    Good Γ (app (sigma (var i)) b) s := by
  obtain ⟨w,r,n,t⟩ := q
  exact ⟨_,.app .refl r,appliedNF (sgNF i) n,useArr (sigmaR v) t⟩

def Spines (k : Nat) :=
  ∀ {Δ : List Term} {z i j : Nat}, R P Δ (var z) U → R P Δ (var i) s →
    R P Δ (var j) (algebra (var i)) → Good Δ (spine k z i j) (pow (pow (var i)))

theorem branches {k z i j : Nat} (ih : Spines k)
    (hz : R P Γ (var z) U) (xi : R P Γ (var i) s)
    (fj : R P Γ (var j) (algebra (var i))) : Good Γ (branch k z i j) (pow (pow (var i))) := by
  have d := ofPow xi
  have p := Has.start d
  have u := universeR (valid p)
  apply absGood d (powNF .var) (theory (valid p))
  apply sigGood (.wk hz d)
  apply absGood u axNF (theory (valid (Has.start u)))
  apply appGood (X := var (i+2)) (.wk p u)
  have h : R P (U :: pow (var i) :: Γ) (var (j+2)) (algebra (var (i+2))) :=
    .wk (.wk fj d) u
  exact appGood h (ih (.start u) (.wk (.wk xi d) u) h)

theorem spines (k : Nat) : Spines k := by
  induction k with
  | zero =>
    intro Δ z i j hz xi fj
    have g : R P Δ (app (var z) (var i)) (arr (algebra (var i)) (pow (pow (var i)))) :=
      .app (A := s) (B := arr (algebra (var 0)) (pow (pow (var 0)))) hz xi
    exact ⟨_,.refl,appliedNF (applyNF .var) .var,useArr g fj⟩
  | succ k ih =>
    intro Δ z i j hz xi fj
    exact Good.before (unfoldSpine k z i j) (branches ih hz xi fj)

theorem shifts (k : Nat) {z : Nat} (hz : R P Γ (var z) U) :
    Good Γ (iter k (var z)) U := by
  cases k with
  | zero => exact vNF hz
  | succ k =>
    have l := theory (valid hz)
    have x := Has.start l
    have h := ofPow (ofPow x)
    have t := arrow h x
    apply Good.before (unfoldShift k z)
    apply absGood l .sort (arrow t h)
    apply absGood t (.pi (powNF (powNF .var)) .var) (.wk h t)
    exact branches (spines k) (.wk (.wk hz l) t) (.wk x t) (.start t)

theorem qPow {i : Nat} (k : Nat) (p : R P Γ (var i) (pow U)) :
    Good Γ (post k (var i)) (pow U) := by
  cases k with
  | zero => exact vNF p
  | succ k =>
    have u := universeR (valid p)
    apply absGood u axNF (theory (valid (Has.start u)))
    rw [postRen]
    apply Good.before (applyPost _ _ _)
    rw [itRight]
    exact appGood (.wk p u) (shifts _ (.start u))

theorem arrGood (x : Good Γ X s) (y : Good Γ Y s) : Good Γ (arr X Y) s := by
  obtain ⟨_,l,h,f⟩ := x
  obtain ⟨_,k,n,g⟩ := y
  exact ⟨_,.pi l (k.ren Nat.succ),.pi h (n.ren _),arrow f g⟩

theorem piGood (x : R P Γ X s) (nx : NF X) (y : Good (X :: Γ) B s) :
    Good Γ (pi X B) s := by
  obtain ⟨_,k,n,g⟩ := y
  exact ⟨_,.pi .refl k,.pi nx n,.prod x g trivial⟩

theorem diagGood (k : Nat) {i : Nat} (x : R P Γ (var i) U) :
    Good Γ (diag (iter k (var i))) s := by
  have u := ofPow (universeR (valid x))
  have p := Has.start u
  have z : R P (pow U :: Γ) (var (i+1)) U := .wk x u
  unfold diag
  rw [itRen]
  exact piGood u (powNF axNF) (arrGood
    (Good.before (sigmaIter _ _ _) (sigGood z (qPow k p)))
    (appGood p (shifts (k+1) z)))

theorem deltaGood (v : Valid P .only Γ) (k : Nat) : Good Γ (post k delta) (pow U) := by
  have u := universeR v
  have z := Has.start u
  have h := arrGood (diagGood k z) (vNFsort (valid z))
  cases k with
  | zero => exact absGood u axNF (theory (valid z)) h
  | succ k =>
    apply absGood u axNF (theory (valid z))
    rw [postRen]
    apply Good.before (applyPost _ _ _)
    rw [itRight]
    apply Good.before .beta
    change Good _ (arr (diag (iter (k+1) (var 0))) s) s
    exact h
where
  vNFsort {Δ} (v : Valid P .only Δ) : Good Δ s s :=
    ⟨_,.refl,.sort,theory v⟩

theorem firstGood (k : Nat) {i : Nat} (x : R P Γ (var i) U) :
    Good Γ (app (sigma (iter k (var i))) delta) s :=
  Good.before (sigmaIter _ _ _) (sigGood x (deltaGood (valid x) k))

private def checkNF : Term → Bool
  | .var _ | .sort _ => true
  | .lam a b | .pi a b => checkNF a && checkNF b
  | .app (.lam _ _) _ => false
  | .app a b => checkNF a && checkNF b

private theorem checked {t : Term} (h : checkNF t = true) : NF t := by
  induction t with
  | var => exact .var
  | sort => exact .sort
  | lam _ _ i j | pi _ _ i j =>
    rw [checkNF, Bool.and_eq_true] at h
    constructor
    · exact i h.1
    · exact j h.2
  | app f a i j =>
    have l : NonLam f := by rintro _ _ rfl; cases h
    have t : checkNF f = true ∧ checkNF a = true := by
      cases f <;> first | exact Bool.and_eq_true_iff.mp h | cases h
    exact .app (i t.1) (j t.2) l

def omegaN := advance 3 Loop.omega
def plusN : Term := dev (plus (var 0))
def stepN : Term := dev (step (var 0))
def deltaN : Term := dev delta

private theorem omegaNF : NF omegaN := checked rfl
private theorem omegaR : R P [] omegaN U :=
  Certify.sound (k := 35) ⟨fun h => .ax h, fun h => by cases h⟩ rfl
private theorem plusNF : NF plusN := checked rfl
private theorem stepNF : NF stepN := checked rfl
private theorem deltaNF : NF deltaN := checked rfl
private theorem deltaR : R P [] deltaN (pow U) :=
  Certify.sound (k := 35) ⟨fun h => .ax h, fun h => by cases h⟩ rfl

/- The only index-dependent syntax in the component normal forms
   occurs in the binder annotations. -/

def cBody : Term := app (app (var 0) omegaN) plusN
def hLast : Term := app (app (app (var 0) deltaN) (var 1)) stepN
def cShell (A : Term) := lam (pow U) (lam A cBody)
def hShell (B E : Term) := lam U (lam B (lam (sh E) (frame hLast)))

private theorem cBodyNF : NF cBody :=
  appliedNF (applyNF omegaNF) plusNF

private theorem hLastNF : NF hLast :=
  appliedNF (appliedNF (applyNF deltaNF) .var) stepNF

theorem frameNF {t : Term} (x : NF t) : NF (frame t) :=
  .pi (powNF (.pi x (x.ren _))) (applyNF (.lam (x.ren _) .var))

theorem frameR {t : Term} (x : R P Γ t s) : R P Γ (frame t) s := by
  have g := arrow x x
  have p := ofPow g
  have l := Has.abs (.start x) g
  exact .prod p (.app (B := s) (.start p) (.wk l p)) trivial

private theorem wkArr (ρ : Nat → Nat) (X Y : Term) :
    (arr X Y).ren ρ = arr (X.ren ρ) (Y.ren ρ) := by
  simp only [arr, ren, ren_ren]; rfl
private theorem subArr (σ : Nat → Term) (X Y : Term) :
    (arr X Y).sub σ = arr (X.sub σ) (Y.sub σ) := by
  simp only [arr, sub, sub_ren_succ]

private theorem wrapLam {g A y : Term} (d : R P Γ g (pi A B))
    (p : R P Γ (pi A B) s) (u : R P (A :: Γ) y (sh A)) :
    CanType P Γ (lam A (app (sh g) y)) := by
  obtain ⟨_,_,l,h,_⟩ := Pair.form p
  have t := Has.app (.wk d l) u
  have r := instantiate (below h l) u
  exact ⟨_,.abs (s := ()) t (.prod l r trivial)⟩

private theorem cFinal {g v T : Term} (d : D P Γ (app g v) T)
    (u : R P Γ g (arr X Y)) (h : CanType P Γ v) :
    R P Γ (app g v) Y := by
  obtain ⟨_,q⟩ := h
  cases Uniqueness.view d with
  | app f a _ =>
    have k := (Uniqueness.piParts (Uniqueness.unique Reflection.oneSort.1 (Subject.sound u) f)).1
    obtain ⟨_,l,w⟩ := (k.trans (Uniqueness.unique Reflection.oneSort.1 a (Subject.sound q))).join
    exact useArr (.reduce rfl u (.pi l .refl)) (.reduce rfl q w)

private theorem cIntro {T : Term} (g : R P Γ (pi U (arr X Y)) s)
    (y : R P (U :: Γ) Y s)
    (d : D P ((pi U (arr X Y)) :: Γ) cBody T) :
    CanType P Γ (lam (pi U (arr X Y)) cBody) := by
  have h := Has.start g
  have j := Valid.extend (valid g) g
  have u := universeR j
  have v : R P (U :: pi U (arr X Y) :: Γ) (dev (shift (var 0))) U :=
    Certify.sound (k := 25) (valid (Has.start u)) rfl
  have w : CanType P (pi U (arr X Y) :: Γ) plusN :=
    wrapLam h (.wk g g) v
  have t := NormalTelescope.anywhere omegaR j
  have a := Has.app h t
  have b := instantiate (below y g) t
  change R P _ _ (((arr X Y).ren (under Nat.succ)).inst omegaN) at a
  rw [wkArr, inst, subArr] at a
  exact ⟨_,.abs (s := ()) (cFinal d a w) (.prod g b trivial)⟩

private theorem upLam {g A : Term} (u : R P Γ A s)
    (d : CanType P (A :: Γ) (lam X g)) : CanType P Γ (lam A (lam X g)) := by
  obtain ⟨_,t⟩ := d
  obtain ⟨_,_,_,b,p⟩ := Repair.generation t
  exact ⟨_,.abs (s := ()) (.abs b p) (.prod u p trivial)⟩

private theorem hIntro {L T : Term} (u : R P Γ (pi (pow U) L) s)
    (b : R P Γ B s)
    (d : D P (sh (pi (pow U) L) :: B :: Γ) (frame hLast) T) :
    CanType P (B :: Γ) (lam (sh (pi (pow U) L)) (frame hLast)) := by
  have e := Has.wk u b
  have c := Has.start e
  have v := valid c
  have pu := ofPow (universeR v)
  have y : R P (pow U :: sh (pi (pow U) L) :: B :: Γ) (dev (plus (var 0))) (pow U) :=
    Certify.sound (k := 25) (valid (Has.start pu)) rfl
  have h : CanType P (sh (pi (pow U) L) :: B :: Γ) stepN :=
    wrapLam c (.wk e e) y
  have t : D P (sh (pi (pow U) L) :: B :: Γ) hLast s := by
    obtain ⟨_,f⟩ := domain d
    obtain ⟨_,g⟩ := domain f
    obtain ⟨_,z⟩ := domain g
    exact z
  have a : CanType P (sh (pi (pow U) L) :: B :: Γ) hLast := by
    apply PairWitness.Stages.combine t _ h
    cases Uniqueness.view t with
    | app j _ _ =>
      apply PairWitness.Stages.combine j _ ⟨_,.wk (.start b) e⟩
      cases Uniqueness.view j with
      | app k _ _ =>
        exact PairWitness.Stages.combine k ⟨_,c⟩ ⟨_,NormalTelescope.anywhere deltaR v⟩
  obtain ⟨_,m⟩ := a
  obtain ⟨_,z⟩ := ProductHead.someSort m t
  exact ⟨_,.abs (s := ()) (frameR z) (.prod e (theory v) trivial)⟩

private theorem cRead {T : Term} (p : R P [pow U] (pi U (arr X Y)) s)
    (y : R P [U,pow U] Y s)
    (d : D P [] (cShell (pi U (arr X Y))) T) :
    CanType P [] (cShell (pi U (arr X Y))) := by
  cases Uniqueness.view d with
  | abs w _ _ =>
    cases Uniqueness.view w with
    | abs body _ _ =>
      exact upLam (ofPow (universeR (NormalTelescope.Tel.nil.valid))) (cIntro p y body)

private theorem hRead {L T : Term} (y : R P [U] B s)
    (p : R P [U] (pi (pow U) L) s) (d : D P [] (hShell B (pi (pow U) L)) T) :
    CanType P [] (hShell B (pi (pow U) L)) := by
  cases Uniqueness.view d with
  | abs w _ _ =>
    cases Uniqueness.view w with
    | abs f _ _ =>
      cases Uniqueness.view f with
      | abs body _ _ =>
        exact upLam (universeR NormalTelescope.Tel.nil.valid) (upLam y (hIntro p y body))

private theorem tick (m : Term) : Red m (dev m) := (Par.id _).triangle.red

theorem progress (k : Nat) (t : Term) : Red t (advance k t) := by
  induction k generalizing t with
  | zero => exact .refl
  | succ k ih => exact (tick _).trans (ih _)

private theorem cFeed (k : Nat) (p : Term) :
    Red (app (C k) p) (app lemmaH (post k p)) := by
  induction k generalizing p with
  | zero => exact .refl
  | succ k ih =>
    apply Red.trans .beta
    change Red (app ((sh (C k)).inst p) (plus p)) _
    rw [sh, inst_ren_succ, ← postRight]
    exact ih _

private theorem hFeed (k : Nat) (x : Term) :
    Red (app (H k) x) (app proofH (iter k x)) := by
  induction k generalizing x with
  | zero => exact .refl
  | succ k ih =>
    apply Red.trans .beta
    change Red (app ((sh (H k)).inst x) (shift x)) _
    rw [sh, inst_ren_succ, ← itRight]
    exact ih _

theorem cPath (k : Nat) :
    Red (C k) (cShell (ind (post k (var 0)))) := by
  have b : Red (app (app (var 0) Loop.omega) (plus (var 0))) cBody :=
    .app (.app .refl (progress 3 _)) (tick _)
  cases k with
  | zero => exact .lam .refl (.lam .refl b)
  | succ k =>
    apply Red.lam .refl
    obtain ⟨_,c⟩ := (PairWitness.Stages.constituents k).1
    rw [NormalTelescope.closedRen c]
    apply Red.trans (cFeed k _)
    rw [postRight]
    apply Red.trans .beta
    exact .lam .refl b

private theorem shiftDiag (x : Term) : sh (diag x) = diag (sh x) := by
  unfold sh diag
  rw [ren, wkArr]
  simp only [sigma, shift, ren, ren_ren]
  rfl

theorem hPath (k : Nat) :
    Red (H k) (hShell (app (sigma (iter k (var 0))) delta) (diag (iter k (var 0)))) := by
  have g : Red (app F (call (var 0) (var 1))) (frame hLast) :=
    .trans (.app .refl (.app (.app (.app .refl (tick delta)) .refl) (tick _))) .beta
  cases k with
  | zero => exact .lam .refl (.lam .refl (.lam .refl g))
  | succ k =>
    apply Red.lam .refl
    obtain ⟨_,h⟩ := (PairWitness.Stages.constituents k).2
    rw [NormalTelescope.closedRen h]
    apply Red.trans (hFeed k _)
    rw [itRight]
    apply Red.trans .beta
    rw [shiftDiag]
    exact .lam .refl (.lam .refl g)

def Clean (m v : Term) := Red m v ∧ NF v ∧ CanType P [] v

theorem cleanC (k : Nat) :
    ∃ X Y, Clean (C k) (cShell (pi U (arr X Y))) := by
  have u := universeR NormalTelescope.Tel.nil.valid
  have p := Has.start (ofPow u)
  have t := universeR (valid p)
  have z := Has.start t
  have q : R P [U,pow U] (var 1) (pow U) := .wk p t
  obtain ⟨X,r,n,x⟩ := sigGood z (qPow k q)
  obtain ⟨Y,l,m,y⟩ := appGood q (shifts k z)
  have a : Red (ind (post k (var 0))) (pi U (arr X Y)) := by
    unfold ind
    rw [postRen]
    exact .pi .refl (.pi r (((applyPost _ _ _).trans l).ren Nat.succ))
  have path : Red (C k) (cShell (pi U (arr X Y))) :=
    (cPath k).trans (.lam .refl (.lam a .refl))
  obtain ⟨_,d⟩ := (PairWitness.Stages.constituents k).1
  exact ⟨X,Y,path,.lam (powNF axNF) (.lam (.pi axNF (.pi n (m.ren _))) cBodyNF),
    cRead (.prod t (arrow x y) trivial) y (Subject.reduction (Subject.sound d) path)⟩

theorem cleanH (k : Nat) :
    ∃ A L, Clean (H k) (hShell A (pi (pow U) L)) := by
  have u := universeR NormalTelescope.Tel.nil.valid
  have z := Has.start u
  obtain ⟨A,r,n,x⟩ := firstGood k z
  obtain ⟨E,l,m,y⟩ := diagGood k z
  obtain ⟨p,L,rfl,l₁,_⟩ := l.pi_inv
  have pp : p = pow U := (powNF axNF).frozen l₁
  subst p
  have path : Red (H k) (hShell A (pi (pow U) L)) :=
    (hPath k).trans (.lam .refl (.lam r (.lam (l.ren _) .refl)))
  obtain ⟨_,d⟩ := (PairWitness.Stages.constituents k).2
  exact ⟨A,L,path,.lam axNF (.lam n (.lam (m.ren _) (frameNF hLastNF))),
    hRead x y (Subject.reduction (Subject.sound d) path)⟩

theorem frameRed (r : Red a b) : Red (frame a) (frame b) :=
  .pi (.pi (.pi r (r.ren _)) .refl) (.app .refl (.lam (r.ren _) .refl))

private theorem frameSub (x : Term) (σ : Nat → Term) :
    (frame x).sub σ = frame (x.sub σ) := by
  simp only [frame, pow, arr, s, sub, sub_ren_succ, lift]

private theorem frameDev (x : Term) : dev (frame x) = frame (dev x) := by
  simp only [frame, pow, arr, s, dev, Development.renames]

/-- Four components may be normalized *separately*. Reducing a whole
    recursive call to a normal form is neither needed nor possible. -/
def run (c h d : Term) := app (app (app c deltaN) h) d

/-- After normalizing the operands there is only the leftmost redex.
    One development and one beta step expose the handler. -/
private theorem devRun {A h d : Term} (c : NF (cShell A)) (f : NF h) (u : NF d) :
    Red (dev (run (cShell A) h d)) (app (app (app h omegaN) (plusN.inst h)) d) := by
  cases c with
  | lam _ body =>
    change Red (app (app ((dev (lam A cBody)).inst (dev deltaN)) (dev h)) (dev d)) _
    rw [body.frozen (tick _), f.frozen (tick _), u.frozen (tick _)]
    exact .app .beta .refl

private theorem handler {A E y d : Term} :
    Red (app (app (app (hShell A E) omegaN) y) d)
      (frame (app (app (app d deltaN) y) (stepN.inst d))) := by
  apply Red.trans (.app (.app .beta .refl) .refl)
  apply Red.trans (.app .beta .refl)
  apply Red.trans .beta
  simp only [inst, frameSub]
  apply frameRed
  change Red (app (app (app d deltaN) ((sh y).inst d)) (stepN.inst d)) _
  rw [sh,inst_ren_succ]
  exact .refl

private theorem furtherH {i : Nat} (x : Clean (H i) a) (y : Clean (H (i+1)) b) :
    Red (plusN.inst a) b := by
  apply y.2.1.down
  have u : Red (plus a) (plusN.inst a) := (tick (plus (var 0))).sub (single a)
  have v : Red (H (i+1)) (plus a) := .lam .refl (.app (x.1.ren _) .refl)
  exact (Conv.red (v.trans u)).symm.trans (.red y.1)

private theorem furtherC {i : Nat} (x : Clean (C i) a) (y : Clean (C (i+1)) b) :
    Red (stepN.inst a) b := by
  apply y.2.1.down
  have u : Red (step a) (stepN.inst a) := (tick (step (var 0))).sub (single a)
  have v : Red (C (i+1)) (step a) := .lam .refl (.app (x.1.ren _) .refl)
  exact (Conv.red (v.trans u)).symm.trans (.red y.1)

structure Stage (i : Nat) (v : Term) : Prop where
  parts : ∃ A B E d, Clean (C i) (cShell A) ∧ Clean (H i) (hShell B E) ∧
    Clean (C (i+1)) d ∧ v = run (cShell A) (hShell B E) d

theorem stage (i : Nat) : ∃ v, Stage i v := by
  obtain ⟨_,_,c⟩ := cleanC i
  obtain ⟨_,_,h⟩ := cleanH i
  obtain ⟨_,_,d⟩ := cleanC (i+1)
  exact ⟨_,⟨_,_,_,_,c,h,d,rfl⟩⟩

variable {i : Nat} {v w : Term}

theorem Stage.path (a : Stage i v) : Red (W i) v := by
  obtain ⟨_,_,_,_,c,h,d,rfl⟩ := a.parts
  exact .app (.app (.app c.1 (tick _)) h.1) d.1

theorem Stage.typed (a : Stage i v) : R P [] v s := by
  have u := Subject.reduction (PairWitness.Stages.ordinary _) a.path
  obtain ⟨A,B,E,t,c,h,d,rfl⟩ := a.parts
  have r : CanType P [] (run (cShell A) (hShell B E) t) := by
    apply PairWitness.Stages.combine u _ d.2.2
    cases Uniqueness.view u with
    | app f _ _ =>
      apply PairWitness.Stages.combine f _ h.2.2
      cases Uniqueness.view f with
      | app g _ _ =>
        exact PairWitness.Stages.combine g c.2.2 ⟨_,deltaR⟩
  obtain ⟨_,z⟩ := r
  obtain ⟨_,j⟩ := ProductHead.someSort z u
  exact j

/-- The interaction with the handler creates three copies of the next
    call. Its new operands normalize independently by confluence. -/
theorem Stage.next (a : Stage i v) (b : Stage (i+1) w) : Red (dev v) (frame w) := by
  obtain ⟨_,_,_,d,c,h,x,rfl⟩ := a.parts
  obtain ⟨A,_,_,_,c',h',y,rfl⟩ := b.parts
  have eq : cShell A = d :=
    x.2.1.frozen (c'.2.1.down ((Conv.red x.1).symm.trans (.red c'.1)))
  apply Red.trans (devRun c.2.1 h.2.1 x.2.1)
  apply Red.trans handler
  apply frameRed
  rw [eq]
  exact .app (.app .refl (furtherH h h')) (furtherC x y)

/-- Exact form of the witnesses, including their closed leaf. -/
inductive Layers : Term → Prop where
  | here {j : Nat} {x : Term} : Stage j x → Layers x
  | next {x : Term} : Layers x → Layers (frame x)

/-- To absorb k arbitrary parallel rounds it suffices to open k layers.
    At depth k the new components can again be left as closed R terms. -/
theorem Stage.cover (a : Stage i v) (k : Nat) :
    ∃ M, Red (advance k v) M ∧ R P [] M s ∧ Layers M := by
  induction k generalizing i v with
  | zero => exact ⟨_,.refl,a.typed,.here a⟩
  | succ k ih =>
    obtain ⟨w,b⟩ := stage (i+1)
    obtain ⟨m,r,t,n⟩ := ih b
    have l : ∀ j {x y : Term}, Red x y → Red (advance j x) (advance j y) := by
      intro j
      induction j with
      | zero => exact fun h => h
      | succ _ it => exact fun h => it (Development.mono h)
    have e : ∀ j (x : Term), advance j (frame x) = frame (advance j x) := by
      intro j
      induction j with
      | zero => exact fun _ => rfl
      | succ j it =>
        intro x
        rw [advance,frameDev,it]
        rfl
    have p := l k (a.next b)
    rw [e] at p
    exact ⟨_,p.trans (frameRed r),frameR t,.next n⟩

/-- Includes reductions under every binder and within all annotations. -/
theorem cofinal (i : Nat) : LambdaInput.Cofinal P [] (W i) := by
  intro y t
  obtain ⟨v,a⟩ := stage i
  obtain ⟨z,l,m⟩ := ((Conv.red t).symm.trans (.red a.path)).join
  obtain ⟨k,u⟩ := Parallel.count m
  obtain ⟨w,h,d,_⟩ := a.cover k
  exact ⟨w,(),l.trans ((Delay.bound u).trans h),d⟩

theorem seedCofinal : LambdaInput.Cofinal P [] seed := cofinal 0

end FrontierResearch.LoopCofinal
