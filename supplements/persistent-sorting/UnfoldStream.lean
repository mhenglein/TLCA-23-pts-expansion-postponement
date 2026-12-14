import UnfoldSimple
import LoopCofinal
import FrontierResearch.HeadFrame

/-! A function-valued instance in the one-sort system. A call takes
    an argument and returns a product which retains the next function
    twice. In one of those positions it is itself applied. -/
namespace FrontierResearch.Unfold.Stream
open Tm Regular Uniqueness Loop LoopCofinal
open Delay (P)
open ContextStep (sh)
open DemandTest (C)
open ExtraArgument.Fixed (NF NonLam)
open HeadCall (CanType)
open LambdaInput (Cofinal)
open PairWitness.Stages (combine)
variable {Γ : List Term} {m t a b f d X Y L Z A B E : Term} {i : Nat}

def T := arr s s
def K := arr T T
def body (g x : Term) :=
  pi K (app (app (var 0) (sh g)) (app (sh g) (sh x)))
def layer (g : Term) := lam s (body (sh g) (var 0))
def code := layer (var 0)
def D₀ : Term := lam U (arr (diag (var 0)) T)
def start (c h : Term) := app (app (app c D₀) h) (step c)
def initial := lam U (lam (app (sigma (var 0)) D₀)
    (lam (diag (var 1)) (layer (start (var 0) (var 1)))))
def H : Nat → Term
  | 0 => initial
  | i+1 => plus (H i)
def W (i : Nat) := start (C i) (H i)

theorem seed : R P [] (W 0) T := Certify.sound (k := 40)
  ⟨fun h => .ax h, fun h => by cases h⟩ rfl

private theorem tick (t : Term) : Red t (dev t) := (Par.id t).triangle.red

private theorem tR (v : Valid P .only Γ) : R P Γ T s :=
  arrow (v.sorts trivial) (v.sorts trivial)

private theorem kR (v : Valid P .only Γ) : R P Γ K s :=
  arrow (tR v) (tR v)

theorem bodyR (u : R P Γ f T) (v : R P Γ a s) : R P Γ (body f a) s := by
  have k := kR (valid v)
  have z : R P (K :: Γ) (var 0) (arr T T) := .start k
  have y : R P (K :: Γ) (app (var 0) (sh f)) T := useArr z (.wk u k)
  exact .prod k (useArr y (.wk (useArr u v) k)) trivial

theorem layerR (u : R P Γ f T) : R P Γ (layer f) T := by
  have x : R P Γ s s := (valid u).sorts trivial
  exact .abs (bodyR (.wk u x) (.start x)) (tR (valid u))

theorem layerSub (g : Term) (σ : Nat → Term) :
    (layer g).sub σ = layer (g.sub σ) := by
  simp only [layer,body,sh,sub,sub_ren_succ]
  rfl

theorem layerRed (q : Red a b) : Red (layer a) (layer b) :=
  .lam .refl (.pi .refl (.app (.app .refl ((q.ren _).ren _))
    (.app ((q.ren _).ren _) .refl)))

private theorem left (i : Nat) : Left (C i) := by
  induction i with
  | zero => exact Loop.left
  | succ _ ih => exact nextLeft ih

private theorem right (i : Nat) (x y c : Term) :
    Red (app (app (app (H i) x) y) c) (layer (start c y)) := by
  induction i generalizing x with
  | zero =>
    apply Red.trans (.app (.app .beta .refl) .refl)
    apply Red.trans (.app .beta .refl)
    apply Red.trans .beta
    simp only [inst,layerSub]
    apply layerRed
    change Red (start c ((sh y).inst c)) _
    rw [sh,inst_ren_succ]
    exact .refl
  | succ i t =>
    apply Red.trans (.app (.app .beta .refl) .refl)
    change Red (app (app (app (((H i).ren Nat.succ).inst x) _) _) _) _
    rw [inst_ren_succ]
    exact t _

theorem next (i : Nat) : Red (W i) (layer (W (i+1))) :=
  .trans (.app (left i D₀ (H i)) .refl) (right i _ _ _)

/-- The first argument of k recovers the exact function type T. -/
private theorem extract (u : D P Γ (layer f) A) : D P Γ f T := by
  have x : D P Γ s s := (valid u).sorts trivial
  have y := (valid x).extend x
  have l : D P (s :: Γ) s s := y.sorts trivial
  have g : D P (s :: Γ) T s := .prod l (.wk l l) trivial
  have w : D P (s :: Γ) K s := .prod g (.wk g g) trivial
  have z : D P (K :: s :: Γ) (var 0) (pi T T) := .start w
  cases view u with
  | abs v _ _ =>
    cases view v with
    | prod _ h _ _ =>
      cases view h with
      | app r _ _ =>
        cases view r with
        | app o b _ =>
          have e := (piParts (unique Reflection.oneSort.1 o z)).1
          have q := Has.conv rfl b (.wk g w) e
          have j := instantiate q (show D P (s :: Γ) (lam T (var 0)) K from .abs (.start g) w)
          change D P _ ((sh (sh f)).inst _) T at j
          rw [sh,inst_ren_succ] at j
          have p := instantiate j x
          rw [sh,inst_ren_succ] at p
          exact p

theorem ordinary (i : Nat) : D P [] (W i) T := by
  induction i with
  | zero => exact Subject.sound seed
  | succ i ih => exact extract (Subject.reduction ih (next i))

private theorem rawHandler (i : Nat) : CanType P [] (H i) := by
  have k : R P [] U s := Certify.certificate (k := 25) rfl
  have l : R P [U] (shift (var 0)) (U.ren Nat.succ) :=
    Certify.sound (k := 25) (valid (Has.start k)) rfl
  induction i with
  | zero =>
    obtain ⟨_,_,e,_,_⟩ := Pair.appInv seed
    obtain ⟨_,_,_,u,_⟩ := Pair.appInv e
    exact ⟨_,u⟩
  | succ i ih =>
    cases i <;> exact PairWitness.Stages.precompose ih l

theorem typed (i : Nat) : R P [] (W i) T := by
  have j := ordinary i
  have t : CanType P [] (W i) := by
    apply combine j _ (PairWitness.Stages.constituents (i+1)).1
    cases view j with
    | app f _ _ =>
      apply combine f _ (rawHandler i)
      cases view f with
      | app z _ _ =>
        obtain ⟨_,_,e,_,_⟩ := Pair.appInv seed
        obtain ⟨_,_,u,_,_⟩ := Pair.appInv e
        obtain ⟨_,_,_,r,_⟩ := Pair.appInv u
        exact combine z (PairWitness.Stages.constituents i).1 ⟨_,r⟩
  obtain ⟨_,x⟩ := t
  have n : NF T := .pi .sort .sort
  exact .reduce rfl x (n.down (unique Reflection.oneSort.1 (Subject.sound x) j))

private theorem ordinaryH (i : Nat) : ∃ A, D P [] (H i) A := by
  cases view (ordinary i) with
  | app f _ _ =>
    cases view f with
    | app _ h _ => exact ⟨_,h⟩

/- The shift machinery is unchanged from LoopCofinal. Only the last
   type in Δ and the code following the recursive call differ. -/
def dn := dev D₀
def inner := app (app (app (var 0) dn) (var 1)) stepN
def shell (B E : Term) := lam U (lam B (lam (sh E) (layer inner)))
def callN (c h d : Term) := app (app (app c dn) h) d

private theorem well : R P [] dn (pow U) :=
  Certify.sound (k := 35) ⟨fun h => .ax h, fun h => by cases h⟩ rfl

private theorem tNF : NF T := .pi .sort .sort

private theorem uNF : NF U := by
  obtain ⟨_,_,_,n,_⟩ := cleanH 0
  cases n with | lam h _ => exact h

private theorem stepNF : NF stepN := by
  obtain ⟨_,_,_,n,_⟩ := cleanH 0
  cases n with | lam _ z =>
    cases z with | lam _ h =>
      cases h with | lam _ p =>
        cases p with | pi q _ =>
          cases q with | pi e _ =>
            cases e with | pi r _ =>
              cases r with | app _ g _ => exact g

private theorem dnNF : NF dn := by
  change NF (lam U (pi (dev (diag (var 0))) T))
  apply NF.lam uNF
  apply NF.pi _ tNF
  have e : NF (dev (diag (var 0))) := by
    repeat' first | apply NF.pi | apply NF.lam | apply NF.app | exact NF.sort |
      exact NF.var | (intro _ _ h; cases h)
  exact e

private theorem appV {i : Nat} (x : NF a) : NF (app (var i) a) :=
  .app .var x (by intro _ _ e; cases e)
private theorem appA (x : NF (app f b)) (y : NF a) : NF (app (app f b) a) :=
  .app x y (by intro _ _ e; cases e)

private theorem innerNF : NF inner := appA (appA (appV dnNF) .var) stepNF

private theorem layerNF (a : NF f) (g : NonLam f) : NF (layer f) :=
  .lam .sort (.pi (.pi tNF tNF) (appA (appV ((a.ren _).ren _))
    (.app ((a.ren _).ren _) .var (NonLam.ren (NonLam.ren g _) _))))

private theorem first (i : Nat) : Good [U] (app (sigma (iter i (var 0))) D₀) s := by
  have v := valid (Has.start (universeR NormalTelescope.Tel.nil.valid))
  have u := universeR v
  have z := Has.start u
  have h := arrGood (diagGood i z)
    (show Good [U,U] T s from ⟨_,.refl,tNF,tR (valid z)⟩)
  apply Good.before (sigmaIter _ _ _)
  apply sigGood (v.vars .zero)
  cases i with
  | zero => exact absGood u uNF ((valid z).sorts trivial) h
  | succ i =>
    apply absGood u uNF ((valid z).sorts trivial)
    rw [postRen]
    apply Good.before (applyPost _ _ _)
    rw [itRight]
    apply Good.before .beta
    exact h

private theorem along (k : Nat) (x : Term) :
    Red (app (H k) x) (app initial (iter k x)) := by
  induction k generalizing x with
  | zero => exact .refl
  | succ k ih =>
    apply Red.trans .beta
    change Red (app ((sh (H k)).inst x) (shift x)) _
    rw [sh, inst_ren_succ, ← itRight]
    exact ih _

private theorem path (k : Nat) :
    Red (H k) (shell (app (sigma (iter k (var 0))) D₀) (diag (iter k (var 0)))) := by
  have g : Red (layer (start (var 0) (var 1))) (layer inner) :=
    layerRed (.app (.app (.app .refl (tick D₀)) .refl) (tick _))
  cases k with
  | zero => exact .lam .refl (.lam .refl (.lam .refl g))
  | succ k =>
    apply Red.lam .refl
    obtain ⟨_,h⟩ := ordinaryH k
    have j : sh (H k) = H k := by
      rw [sh,ren_as_sub,NormalTelescope.scope h _ var (by intro i a; cases a),sub_id]
    rw [show (H k).ren Nat.succ = H k from j]
    apply Red.trans (along k _)
    rw [itRight]
    apply Red.trans .beta
    have e (x : Term) : sh (diag x) = diag (sh x) := by
      simp only [sh,diag,arr,sigma,shift,ren,ren_ren]
      rfl
    rw [e]
    exact .lam .refl (.lam .refl g)

private theorem readInner (u : R P Γ (pi (pow U) L) s) (b : R P Γ B s)
    (j : D P (sh (pi (pow U) L) :: B :: Γ) inner T) :
    R P (sh (pi (pow U) L) :: B :: Γ) inner T := by
  have e := Has.wk u b
  have c := Has.start e
  have v := valid c
  have pu : R P _ (pow U) s := arrow (universeR v) (v.sorts trivial)
  have y : R P (pow U :: sh (pi (pow U) L) :: B :: Γ) plusN (pow U) :=
    Certify.sound (k := 25) (valid (Has.start pu)) rfl
  have h : CanType P (sh (pi (pow U) L) :: B :: Γ) stepN := by
    have form := Has.wk e e
    obtain ⟨_,_,l,r,_⟩ := Pair.form form
    have t := Has.app (.wk c l) y
    have x := instantiate (below r l) y
    exact ⟨_,.abs (s := ()) t (.prod l x trivial)⟩
  have a : CanType P (sh (pi (pow U) L) :: B :: Γ) inner := by
    apply combine j _ h
    cases view j with
    | app t _ _ =>
      apply combine t _ ⟨_,.wk (.start b) e⟩
      cases view t with
      | app k _ _ => exact combine k ⟨_,c⟩ ⟨_,NormalTelescope.anywhere well v⟩
  obtain ⟨_,m⟩ := a
  exact .reduce rfl m (tNF.down (unique Reflection.oneSort.1 (Subject.sound m) j))

private theorem readH (y : R P [U] B s) (u : R P [U] (pi (pow U) L) s)
    (d : D P [] (shell B (pi (pow U) L)) A) :
    CanType P [] (shell B (pi (pow U) L)) := by
  have g := universeR NormalTelescope.Tel.nil.valid
  cases view d with
  | abs a _ _ =>
    cases view a with
    | abs f _ _ =>
      cases view f with
      | abs z _ _ =>
        have b := layerR (readInner u y (extract z))
        have p := Has.prod (u := ()) (.wk u y) (tR (valid b)) trivial
        have q := Has.prod (u := ()) y p trivial
        exact ⟨_,.abs (s := ()) (.abs (s := ()) (.abs (s := ()) b p) q)
          (.prod g q trivial)⟩

private theorem normalH (i : Nat) : ∃ B E, Clean (H i) (shell B E) := by
  have z := Has.start (universeR NormalTelescope.Tel.nil.valid)
  obtain ⟨A,r,n,x⟩ := first i
  obtain ⟨E,l,m,y⟩ := diagGood i z
  obtain ⟨p,L,rfl,l₁,_⟩ := l.pi_inv
  have pp : p = pow U := (NF.pi uNF NF.sort).frozen l₁
  subst p
  have q : Red (H i) (shell A (pi (pow U) L)) :=
    (path i).trans (.lam .refl (.lam r (.lam (l.ren _) .refl)))
  obtain ⟨_,d⟩ := ordinaryH i
  exact ⟨_,_,q,.lam uNF (.lam n (.lam (m.ren _) (layerNF innerNF
    (by intro _ _ e; cases e)))),readH x y (Subject.reduction d q)⟩

/-- The normal forms of all four operands are chosen separately. -/
structure Stage (i : Nat) (v : Term) : Prop where
  parts : ∃ A B E d, Clean (C i) (cShell A) ∧ Clean (H i) (shell B E) ∧
    Clean (C (i+1)) d ∧ v = callN (cShell A) (shell B E) d

theorem stage (i : Nat) : ∃ v, Stage i v := by
  obtain ⟨_,_,c⟩ := cleanC i
  obtain ⟨_,_,h⟩ := normalH i
  obtain ⟨_,_,d⟩ := cleanC (i+1)
  exact ⟨_,⟨_,_,_,_,c,h,d,rfl⟩⟩

variable {v w : Term}
theorem Stage.path (g : Stage i v) : Red (W i) v := by
  obtain ⟨_,_,_,_,c,h,d,rfl⟩ := g.parts
  exact .app (.app (.app c.1 (tick _)) h.1) d.1

theorem Stage.nonLam (g : Stage i v) : NonLam v := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := g.parts
  intro _ _ e; cases e

theorem Stage.typed (g : Stage i v) : R P [] v T := by
  have j := Subject.reduction (ordinary _) g.path
  obtain ⟨A,B,E,d,c,h,x,rfl⟩ := g.parts
  have l : CanType P [] (callN (cShell A) (shell B E) d) := by
    apply combine j _ x.2.2
    cases view j with
    | app f _ _ =>
      apply combine f _ h.2.2
      cases view f with
      | app z _ _ => exact combine z c.2.2 ⟨_,well⟩
  obtain ⟨_,t⟩ := l
  exact .reduce rfl t (tNF.down (unique Reflection.oneSort.1 (Subject.sound t) j))

private theorem enter (c : NF (cShell A)) (f : NF t) (u : NF d) :
    Red (dev (callN (cShell A) t d)) (app (app (app t omegaN) (plusN.inst t)) d) := by
  cases c with
  | lam _ h =>
    change Red (app (app ((dev (lam A cBody)).inst (dev dn)) (dev t)) (dev d)) _
    rw [h.frozen (tick _),f.frozen (tick _),u.frozen (tick _)]
    exact .app .beta .refl

private theorem handler :
    Red (app (app (app (shell A E) omegaN) t) d)
      (layer (callN d t (stepN.inst d))) := by
  apply Red.trans (.app (.app .beta .refl) .refl)
  apply Red.trans (.app .beta .refl)
  apply Red.trans .beta
  simp only [inst,layerSub]
  apply layerRed
  change Red (callN d ((sh t).inst d) (stepN.inst d)) _
  rw [sh,inst_ren_succ]
  exact .refl

theorem Stage.next (g : Stage i v) (h : Stage (i+1) w) :
    Red (dev v) (layer w) := by
  obtain ⟨_,B,E,d,c,t,x,rfl⟩ := g.parts
  obtain ⟨A,B',E',d',c',t',y,rfl⟩ := h.parts
  have eq : cShell A = d :=
    x.2.1.frozen (c'.2.1.down ((Conv.red x.1).symm.trans (.red c'.1)))
  have a : Red (plusN.inst (shell B E)) (shell B' E') := by
    have r : Red (H (i+1)) (plus (shell B E)) := .lam .refl (.app (t.1.ren _) .refl)
    have p := r.trans ((tick (plus (var 0))).sub (single (shell B E)))
    exact t'.2.1.down ((Conv.red p).symm.trans (.red t'.1))
  have b : Red (stepN.inst d) d' := by
    have r : Red (C (i+2)) (step d) := .lam .refl (.app (x.1.ren _) .refl)
    have p := r.trans ((tick (step (var 0))).sub (single d))
    exact y.2.1.down ((Conv.red p).symm.trans (.red y.1))
  apply Red.trans (enter c.2.1 t.2.1 x.2.1)
  apply Red.trans handler
  apply layerRed
  rw [eq]
  exact .app (.app .refl a) b

/- Finite expressions. A fully reduced function of type T has
   annotation ★ whenever it is a lambda. -/

private theorem applyNF (u : R P Γ f T) (n : NF f)
    (y : R P Γ a s) (v : NF a) (h : NonLam a) : Good Γ (app f a) s := by
  by_cases e : ∃ A b, f = lam A b
  · obtain ⟨_,_,rfl⟩ := e
    obtain ⟨_,_,p,x,_⟩ := Repair.generation u
    obtain ⟨_,_,eq,l,r⟩ := p.pi_inv
    cases eq
    cases n with
    | lam g m =>
      cases g.frozen l
      exact ⟨_,.beta,m.inst v h,instantiate (.reduce rfl x r) y⟩
  · exact ⟨_,.refl,.app n v (fun h => e ⟨_,_,h⟩),useArr u y⟩

private theorem layerGood (u : R P Γ f T) (n : NF f) : Good Γ (layer f) T := by
  have x : R P Γ s s := (valid u).sorts trivial
  have y := Has.start x
  have k := kR (valid y)
  have g : R P (K :: s :: Γ) (sh (sh f)) T := .wk (.wk u x) k
  have z : R P (K :: s :: Γ) (var 0) (arr T T) := .start k
  have a := useArr z g
  obtain ⟨m,r,p,w⟩ := applyNF g ((n.ren _).ren _)
    (show R P (K :: s :: Γ) (var 1) s from .wk y k) .var (by intro _ _ e; cases e)
  exact ⟨_,.lam .refl (.pi .refl (.app .refl r)),
    .lam .sort (.pi (.pi tNF tNF) (appA (appV ((n.ren _).ren _)) p)),
    .abs (.prod k (useArr a w) trivial) (tR (valid u))⟩

def openFn := finite (more code) (var 0)

theorem oneMore (n : Nat) : openFn (n+1) = layer (openFn n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (openFn (n+1)).sub (keep code) = _
    rw [ih,layerSub]
    exact congrArg layer ih

theorem openGood (n : Nat) : Good [T] (openFn n) T := by
  induction n with
  | zero => exact ⟨_,.refl,.var,.start (tR NormalTelescope.Tel.nil.valid)⟩
  | succ n ih =>
    obtain ⟨_,r,k,y⟩ := ih
    rw [oneMore]
    exact Good.before (layerRed r) (layerGood y k)

theorem openCall (n : Nat) : Good [T] (finite (more code) (app (var 0) s) n) s := by
  have t : finite (more code) (app (var 0) s) n = app (openFn n) s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [finite,ih]; rfl
  rw [t]
  obtain ⟨_,r,k,y⟩ := openGood n
  exact Good.before (.app r .refl)
    (applyNF y k ((valid y).sorts trivial) .sort (by intro _ _ e; cases e))

theorem openCofinal (n : Nat) : Cofinal P [T] (finite (more code) (app (var 0) s) n) := by
  obtain ⟨_,r,k,y⟩ := openCall n
  intro v p
  exact ⟨_,(),k.down ((Conv.red p).symm.trans (.red r)),y⟩

private theorem sequenceOf (i : Nat) :
    ∃ r : Nat → Term, (∀ n, Stage (i+n) (r n)) ∧
      ∀ n, Red (dev (r n)) (code.inst (r (n+1))) := by
  let r (n : Nat) := Classical.choose (stage (i+n))
  have g (n : Nat) : Stage (i+n) (r n) := Classical.choose_spec (stage (i+n))
  have p (n : Nat) : Red (dev (r n)) (code.inst (r (n+1))) := by
    rw [code,inst,layerSub]
    exact (g n).next (g (n+1))
  exact ⟨r,g,p⟩

/-- At the closed call every stage may be a function at the next
    development. The remaining argument is untouched in each open test. -/
theorem recovery (i : Nat) : Cofinal P [] (app (W i) s) := by
  obtain ⟨r,g,p⟩ := sequenceOf i
  apply LambdaInput.Cofinal.back _ (Red.app (g 0).path .refl)
  exact oneHole (m := app (var 0) s) p (fun n => (g n).nonLam) (fun n => (g n).typed)
    (fun k => ⟨k,Nat.le_refl _,openCofinal k⟩)

theorem functions (i : Nat) : Root.Handles P [] (W i) T := by
  obtain ⟨r,g,p⟩ := sequenceOf i
  intro z r₀
  refine Spines.expandH (P := P) (Γ := []) (T := T) ?_ (g 0).path r₀
  intro o e
  refine System.handles (m := var 0) (iterate p (fun n => (g n).nonLam)) ?_ e
  intro k
  refine ⟨k,_,T,Nat.le_refl _,plugMap (g k).typed,?_,.red .refl⟩
  obtain ⟨_,l,h,y⟩ := openGood k
  intro v a
  exact ⟨_,_,h.down ((Conv.red a).symm.trans (.red l)),.refl,y⟩

theorem normalCodes : Bodies P [] (fun _ => T) (fun _ => code) where
  types _ := by
    have z : SortWitness.NoPi s := by intro _ _ l; cases l.fromSort
    exact ⟨1,(),.arrow (.leaf .sort z) (.leaf .sort z),tR NormalTelescope.Tel.nil.valid⟩
  code _ :=
    ⟨code,.refl,layerNF .var (by intro _ _ e; cases e),
      layerR (.start (tR NormalTelescope.Tel.nil.valid))⟩

/-- The function may now occur anywhere in an open cofinally sorted
    term, including below binders and as a value supplied to other functions. -/
theorem arbitrary (i : Nat) (h : Cofinal P [T] m) : Cofinal P [] (m.inst (W i)) := by
  obtain ⟨r,g,d⟩ := sequenceOf i
  have p : Steps r (fun _ => code) := ⟨d,fun n _ _ e => ((g n).nonLam e).elim⟩
  apply LambdaInput.Cofinal.back _ (Root.arg m (g 0).path)
  exact recursiveCofinal h normalCodes p (fun k => ⟨k,_,Nat.le_refl _,.refl,(g k).typed⟩)

theorem front (i : Nat) :
    Red (app (W i) s) (pi K (app (app (var 0) (W (i+1))) (app (W (i+1)) s))) := by
  apply Red.trans (.app (next i) .refl)
  apply Red.trans .beta
  have q : (W (i+1)).ren Nat.succ = W (i+1) := by
    rw [ren_as_sub,NormalTelescope.scope (ordinary _) _ var
      (by intro _ h; cases h),sub_id]
  have k : (sh (sh (W (i+1)))).sub (lift (single s)) = W (i+1) := by
    rw [sh,sub_ren_succ,← inst,sh,inst_ren_succ,q]
  simp only [body,inst,sub,k]
  exact .refl

open HeadFrame (mass)

private theorem smaller (i : Nat) (r : Red (app (W i) s) v) (n : NF v) :
    ∃ a, Red (app (W (i+1)) s) a ∧ NF a ∧ mass a < mass v := by
  have p := n.down ((Conv.red (front i)).symm.trans (.red r))
  obtain ⟨_,_,rfl,_,q⟩ := p.pi_inv
  obtain ⟨_,_,l,t,h⟩ := Root.fromApp q
  rcases h with rfl | ⟨_,_,rfl,_⟩
  · cases n with
    | pi _ j =>
      cases j with
      | app _ a _ => exact ⟨_,t,a,by simp only [mass]; omega⟩
  · obtain ⟨_,_,m,_,e⟩ := Root.fromApp l
    cases NF.var.frozen m
    rcases e with e | ⟨_,_,e,_⟩ <;> cases e

theorem noNormal (i : Nat) : FailedReturn.NoNormal (app (W i) s) := by
  suffices ∀ k j (v : Term), mass v < k → Red (app (W j) s) v → ¬ NF v by
    exact fun _ r => this _ i _ (Nat.lt_succ_self _) r
  intro k
  induction k with
  | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    intro j v h r n
    obtain ⟨_,p,q,l⟩ := smaller j r n
    exact ih (j+1) _ (by omega) p q

theorem noFunctionNormal (i : Nat) : FailedReturn.NoNormal (W i) := by
  intro f r n
  obtain ⟨_,_,l,z,t⟩ := functions i r
  cases n.frozen l
  cases tNF.frozen z
  obtain ⟨_,u,h,_⟩ := applyNF t n ((valid t).sorts trivial) .sort
    (by intro _ _ e; cases e)
  exact noNormal i ((Red.app r .refl).trans u) h

end FrontierResearch.Unfold.Stream
