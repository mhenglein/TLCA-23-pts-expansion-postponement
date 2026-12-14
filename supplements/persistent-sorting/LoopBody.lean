import LoopSorts
import PersistentSorting

/-! The C018 control with an arbitrary body in place of the fixed frame.
    The body itself may contain redexes and may have no normal form. -/

namespace FrontierResearch.LoopCofinal.Body
open Tm Regular Loop DemandTest
open Delay (P advance)
open ContextStep (sh)
open LambdaInput (Cofinal)
open ExtraArgument.Fixed (NF NonLam)

variable {Γ : List Term} {A B E X Y Z T a b c d t v w y : Term} {i : Nat}

/-- The stored index 0 is a type, not a variable of function type. -/
def plug (b t : Term) := b.inst t
def handler (B E b : Term) := lam U (lam B (lam (sh E) (plug b hLast)))

private theorem forgetLast (p : Red (sh a) b) : ∃ z, b = sh z := by
  refine ⟨b.ren Nat.pred, ?_⟩
  unfold sh
  rw [ren_ren]
  have l := Thin.through (ρ := id) (τ := fun n => Nat.pred n + 1) p (by
    simp only [sh, ren_ren]; rfl)
  rw [Spines.renId] at l
  exact l

private theorem arrRen (X Y : Term) (ρ : Nat → Nat) :
    (arr X Y).ren ρ = arr (X.ren ρ) (Y.ren ρ) := by
  simp only [arr, ren, ren_ren]; rfl

private theorem arrSub (X Y : Term) (σ : Nat → Term) :
    (arr X Y).sub σ = arr (X.sub σ) (Y.sub σ) := by
  simp only [arr, sub, sub_ren_succ]

/-- At the application h Ω* (h⁺)* the last result cannot depend on h.
    This is a fact about assignments, including their trailing reductions. -/
private theorem independent {o l : Term} (closed : o.ren Nat.succ = o)
    (g : R P (pi U (arr X Y) :: Γ) (app (app (var 0) o) l) T) :
    ∃ V, T = sh V := by
  obtain ⟨_,_,h,_,t⟩ := Pair.appInv g
  obtain ⟨_,_,f,_,m⟩ := Pair.appInv h
  obtain ⟨_,_,eq,_,w⟩ := (Pair.varInv f .zero).pi_inv
  cases eq
  have r := (w.sub (single o)).trans m
  rw [arrRen,arrSub] at r
  obtain ⟨_,_,eq,_,k⟩ := r.pi_inv
  cases eq
  have l := (k.sub (single l)).trans t
  rw [← inst, inst_ren_succ, sub_ren] at l
  change Red (Y.sub (fun n => single o (under Nat.succ n))) T at l
  have j : (fun n => single o (under Nat.succ n)) =
      fun n => (single o n).ren Nat.succ := by
    funext n
    cases n with
    | zero => exact closed.symm
    | succ => rfl
  rw [j, ← ren_sub] at l
  exact forgetLast l

private theorem independentCall
    (g : R P [] (app (cShell (pi U (arr X Y))) deltaN) (pi A T)) :
    ∃ V, T = sh V := by
  obtain ⟨_,_,f,_,t⟩ := Pair.appInv g
  obtain ⟨_, _, path, h, _⟩ := Repair.generation f
  obtain ⟨_,_,eq,_,m⟩ := path.pi_inv
  cases eq
  obtain ⟨_,_,path',k,_⟩ := Repair.generation h
  obtain ⟨_,rfl⟩ := independent rfl k
  have q := ((path'.trans m).sub (single deltaN)).trans t
  rw [sub, sub_ren_succ] at q
  obtain ⟨_,_,eq,_,l⟩ := q.pi_inv
  cases eq
  exact forgetLast l

theorem plugR (k : R P [s] b s) (u : R P Γ t s) : R P Γ (plug b t) s := by
  apply transport k (σ := single t)
  refine ⟨valid u, ?_⟩
  intro i A l
  cases l with
  | zero => exact u
  | succ l => cases l

private theorem productType (g : R P Γ (pi A B) T) : T = s := by
  generalize eq : pi A B = m at g
  induction g generalizing A B with
  | prod => rfl
  | reduce _ _ p i => rw [i eq] at p; exact p.fromSort
  | @wk _ m _ _ _ _ _ i _ =>
    cases m with
    | pi => cases eq; rw [i rfl]; rfl
    | _ => cases eq
  | conv e => cases e
  | _ => cases eq

private theorem changeHandler (k : R P [s] b s) (g : R P Γ (hShell B E) T) :
    R P Γ (handler B E b) T := by
  obtain ⟨_,_,r,x,p⟩ := Repair.generation g
  obtain ⟨_,_,l,u,q⟩ := Repair.generation x
  obtain ⟨_,_,j,f,t⟩ := Repair.generation u
  have a := productType f
  cases a
  obtain ⟨_,d⟩ := domain f
  obtain ⟨_,e⟩ := domain d
  obtain ⟨_,w⟩ := domain e
  exact .reduce rfl (.abs (.reduce rfl (.abs
    (.reduce rfl (.abs (plugR k w) t) j) q) l) p) r

structure Cell (i : Nat) (b v : Term) : Prop where
  parts : ∃ X Y B E d, Clean (C i) (cShell (pi U (arr X Y))) ∧
    Clean (H i) (hShell B E) ∧ Clean (C (i+1)) d ∧
    v = run (cShell (pi U (arr X Y))) (handler B E b) d

theorem cell (i : Nat) (b : Term) : ∃ v, Cell i b v := by
  obtain ⟨_,_,c⟩ := cleanC i
  obtain ⟨_,_,h⟩ := cleanH i
  obtain ⟨_,_,d⟩ := cleanC (i+1)
  exact ⟨_,⟨_,_,_,_,_,c,h,d,rfl⟩⟩

theorem Cell.typed (g : Cell i b v) (k : R P [s] b s) : R P [] v s := by
  obtain ⟨X,Y,B,E,d,c,h,u,rfl⟩ := g.parts
  have old : Stage i (run (cShell (pi U (arr X Y))) (hShell B E) d) :=
    ⟨_,_,_,_,c,h,u,rfl⟩
  obtain ⟨_,_,j,x,r⟩ := Pair.appInv old.typed
  obtain ⟨_,_,f,y,l⟩ := Pair.appInv j
  obtain ⟨_,rfl⟩ := independentCall f
  rw [sh,inst_ren_succ] at l
  have f' := Has.app f (changeHandler k y)
  rw [sh,inst_ren_succ] at f'
  exact .reduce rfl (.app (.reduce rfl f' l) x) r

private theorem tick (t : Term) : Red t (dev t) := (Par.id t).triangle.red

theorem plugSub (k : R P [s] b s) (t : Term) (σ : Nat → Term) :
    (plug b t).sub σ = plug b (t.sub σ) := by
  unfold plug inst
  rw [sub_sub]
  apply NormalTelescope.scope k
  rintro (_|i) h
  · rfl
  · cases Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h)

theorem plugRed (x : Red a b) (y : Red t w) : Red (plug a t) (plug b w) :=
  (x.sub (single t)).trans (Root.arg b y)

theorem plugDev (b : Term) (h : NonLam t) :
    dev (plug b t) = plug (dev b) (dev t) := by
  unfold plug inst
  rw [NormalReturn.devSub _ _ (by
    rintro (_|i) _
    · exact h
    · intro _ _ eq; cases eq)]
  apply congrArg (dev b).sub
  funext n
  cases n <;> rfl

private theorem devRun (g : NF (cShell A)) (h : NF (hShell B E)) (u : NF d) :
    Red (dev (run (cShell A) (handler B E b) d))
      (app (app (app (handler B E (dev b)) omegaN)
        (plusN.inst (handler B E (dev b)))) d) := by
  have a : dev (handler B E b) = handler B E (dev b) := by
    cases h with
    | lam x i =>
      cases i with
      | lam y j =>
        cases j with
        | lam z _ =>
          simp only [handler, dev, x.frozen (tick _), y.frozen (tick _),
            z.frozen (tick _), plugDev _ (show NonLam hLast by intro _ _ e; cases e)]
          rfl
  cases g with
  | lam _ body =>
    change Red (app (app ((dev (lam A cBody)).inst (dev deltaN)) (dev (handler B E b)))
      (dev d)) _
    rw [body.frozen (tick _), a, u.frozen (tick _)]
    exact .app .beta .refl

private theorem openHandler (k : R P [s] b s) :
    Red (app (app (app (handler B E b) omegaN) y) d)
      (plug b (app (app (app d deltaN) y) (stepN.inst d))) := by
  apply Red.trans (.app (.app .beta .refl) .refl)
  apply Red.trans (.app .beta .refl)
  apply Red.trans .beta
  simp only [inst, plugSub k]
  apply Root.arg
  change Red (app (app (app d deltaN) ((sh y).inst d)) (stepN.inst d)) _
  rw [sh,inst_ren_succ]
  exact .refl

private theorem stepCall (x : Clean (C i) a) (y : Clean (C (i+1)) c) :
    Red (stepN.inst a) c := by
  apply y.2.1.down
  have u : Red (step a) (stepN.inst a) := (tick (step (var 0))).sub (single a)
  have v : Red (C (i+1)) (step a) := .lam .refl (.app (x.1.ren _) .refl)
  exact (Conv.red (v.trans u)).symm.trans (.red y.1)

private def argN := dev (shift (var 0))
private def ann₁ (B : Term) := (B.ren (under Nat.succ)).sub (single argN)
private def ann₂ (Z : Term) :=
  (Z.ren (under (under Nat.succ))).sub (lift (single argN))
private def inner (t : Term) :=
  (t.ren (under (under (under Nat.succ)))).sub (lift (lift (single argN)))

private theorem bare (B Z t : Term) :
    Red (plusN.inst (lam U (lam B (lam Z t))))
      (lam U (lam (ann₁ B) (lam (ann₂ Z) (inner t)))) :=
  .lam .refl .beta

private theorem annotations {B' E' : Term}
    (q : Red (lam U (lam B (lam Z t))) (hShell B' E')) :
    Red B B' ∧ Red Z (sh E') := by
  obtain ⟨_,_,eq,_,f⟩ := Root.fromLam q
  cases eq
  obtain ⟨_,_,eq,x,g⟩ := Root.fromLam f
  cases eq
  obtain ⟨_,_,eq,y,_⟩ := Root.fromLam g
  cases eq
  exact ⟨x,y⟩

private theorem stepHandler {B' E' : Term} (k : R P [s] b s)
    (x : Clean (H i) (hShell B E)) (y : Clean (H (i+1)) (hShell B' E')) :
    Red (plusN.inst (handler B E b)) (handler B' E' b) := by
  have u : Red (plus (hShell B E)) (plusN.inst (hShell B E)) :=
    (tick (plus (var 0))).sub (single (hShell B E))
  have v : Red (H (i+1)) (plus (hShell B E)) := .lam .refl (.app (x.1.ren _) .refl)
  have q := (v.trans u).trans (bare B (sh E) (frame hLast))
  obtain ⟨r,l⟩ := annotations (y.2.1.down ((Conv.red q).symm.trans (.red y.1)))
  apply Red.trans (bare _ _ _)
  have z : inner (plug b hLast) = plug b hLast := by
    rw [inner, ren_as_sub, plugSub k, plugSub k]
    rfl
  rw [z]
  exact .lam .refl (.lam r (.lam l .refl))

/-- Develop once, then choose a newly sorted version of the body.
    The choice is shared by this layer and the handler for the next. -/
theorem Cell.next (g : Cell i b v) (p : Red (dev b) a) (k : R P [s] a s)
    (f : Cell (i+1) a w) : Red (dev v) (plug a w) := by
  obtain ⟨_,_,B,E,d,c,h,x,rfl⟩ := g.parts
  obtain ⟨X,Y,_,_,_,c',h',y,rfl⟩ := f.parts
  have eq : cShell (pi U (arr X Y)) = d :=
    x.2.1.frozen (c'.2.1.down ((Conv.red x.1).symm.trans (.red c'.1)))
  have q : Red (handler B E (dev b)) (handler B E a) :=
    .lam .refl (.lam .refl (.lam .refl (plugRed p .refl)))
  apply Red.trans (devRun c.2.1 h.2.1 x.2.1)
  apply Red.trans (.app (.app (.app q .refl) (Root.arg plusN q)) .refl)
  apply Red.trans (openHandler k)
  apply Root.arg
  rw [eq]
  exact .app (.app .refl (stepHandler k h h')) (stepCall x y)

private theorem advanceRed (j : Nat) (p : Red a b) :
    Red (advance j a) (advance j b) := by
  induction j generalizing a b with
  | zero => exact p
  | succ _ it => exact it (Development.mono p)

private theorem advances (j : Nat) (a : Term) : Red a (advance j a) := by
  induction j generalizing a with
  | zero => exact .refl
  | succ _ it => exact (tick _).trans (it _)

theorem advancePlug (j : Nat) (b : Term) (p : D P Γ t s) :
    advance j (plug b t) = plug (advance j b) (advance j t) := by
  induction j generalizing b t with
  | zero => rfl
  | succ _ it =>
    have x : NonLam t := by
      rintro _ _ rfl
      exact SortPaths.noLambda p
    rw [advance,plugDev b x]
    exact it _ (Subject.reduction p (tick t))

theorem Cell.cover (g : Cell i b v) (k : R P [s] b s) (h : Cofinal P [s] b) (j : Nat) :
    ∃ M, Red (advance j v) M ∧ R P [] M s := by
  induction j generalizing i v b with
  | zero => exact ⟨_,.refl,g.typed k⟩
  | succ j ih =>
    obtain ⟨a,_,p,k'⟩ := h (tick b)
    have h' := h.red ((tick b).trans p)
    obtain ⟨w,f⟩ := cell (i+1) a
    have r := advanceRed j (g.next p k' f)
    rw [advancePlug _ _ (Subject.sound (f.typed k'))] at r
    obtain ⟨M,l,x⟩ := ih f k' h'
    obtain ⟨z,_,q,y⟩ := h' (advances j a)
    exact ⟨_,r.trans (plugRed q l),plugR y x⟩

theorem Cell.cofinal (g : Cell i b v) (k : R P [s] b s) (h : Cofinal P [s] b) :
    Cofinal P [] v := by
  intro y t
  obtain ⟨j,u⟩ := Parallel.count t
  obtain ⟨w,p,d⟩ := g.cover k h j
  exact ⟨w,(),(Delay.bound u).trans p,d⟩

/-- Same four operands as C018. Inside the handler use the actual
    expression b under X : ★ in the position of the body of F. -/
def worker : Nat → Term → Term
  | 0, b => lam U (lam (app (sigma (var 0)) delta)
      (lam (diag (var 1)) (app (lam s b) (call (var 0) (var 1)))))
  | i+1, b => plus (worker i b)

def loop (i : Nat) (b : Term) := call (C i) (worker i b)

theorem loopRed (i : Nat) (h : Red a b) : Red (loop i a) (loop i b) := by
  have z : Red (worker i a) (worker i b) := by
    induction i with
    | zero => exact .lam .refl (.lam .refl (.lam .refl (.app (.lam .refl h) .refl)))
    | succ _ ih => exact .lam .refl (.app (ih.ren _) .refl)
  exact .app (.app .refl z) .refl

private theorem workerPath (k : R P [s] b s) (g : Clean (H i) (hShell B E)) :
    Red (worker i b) (handler B E b) := by
  induction i generalizing B E with
  | zero =>
    obtain ⟨x,y⟩ := annotations (B := app (sigma (var 0)) delta)
      (Z := diag (var 1)) (t := app F (call (var 0) (var 1))) g.1
    have p : Red (call (var 0) (var 1)) hLast :=
      .app (.app (.app .refl (tick delta)) .refl) (tick _)
    exact .lam .refl (.lam x (.lam y (.trans (.app .refl p) .beta)))
  | succ i ih =>
    obtain ⟨X,Y,c⟩ := cleanH i
    have w := ih c
    have p : Red (worker (i+1) b) (plus (handler X (pi (pow U) Y) b)) :=
      .lam .refl (.app (w.ren _) .refl)
    have q : Red (plus (handler X (pi (pow U) Y) b))
        (plusN.inst (handler X (pi (pow U) Y) b)) :=
      (tick (plus (var 0))).sub (single (handler X (pi (pow U) Y) b))
    exact (p.trans q).trans (stepHandler k c g)

theorem Cell.path (g : Cell i b v) (k : R P [s] b s) : Red (loop i b) v := by
  obtain ⟨_,_,_,_,_,c,h,d,rfl⟩ := g.parts
  exact .app (.app (.app c.1 (tick _)) (workerPath k h)) d.1

/-- It suffices that every reduct of b under X : ★ has a further R
    sorting. No sortability premise on the initial term is needed. -/
theorem recovery (i : Nat) (h : Cofinal P [s] b) : Cofinal P [] (loop i b) := by
  obtain ⟨a,_,p,k⟩ := h .refl
  obtain ⟨_,g⟩ := cell i a
  exact (g.cofinal k (h.red p)).back ((loopRed i p).trans (g.path k))

theorem necessary {m : Term} (u : Conv m (loop i b)) (h : ¬ Cofinal P [] m) :
    ∃ v, Red b v ∧ ∀ w, Red v w → ¬ R P [s] w s := by
  apply Classical.byContradiction
  intro r
  apply h
  obtain ⟨z,p,q⟩ := u.join
  apply LambdaInput.Cofinal.back _ p
  apply LambdaInput.Cofinal.red _ q
  apply recovery
  intro v k
  apply Classical.byContradiction
  intro no
  exact r ⟨v,k,fun w l t => no ⟨w,(),l,t⟩⟩

/- Raw terms before the independent reductions of the operands. -/

private theorem carry (p : Red (pi X (sh Y)) T) : ∃ A B, T = pi A (sh B) := by
  obtain ⟨_,_,rfl,_,k⟩ := p.pi_inv
  obtain ⟨_,rfl⟩ := forgetLast k
  exact ⟨_,_,rfl⟩

private theorem rawC (g : R P Γ (C i) T) : ∃ A X Y, T = pi A (pi X (sh Y)) := by
  induction i generalizing Γ T with
  | zero =>
    obtain ⟨_,_,l,h,_⟩ := Repair.generation g
    obtain ⟨_,_,eq,_,r⟩ := l.pi_inv
    cases eq
    obtain ⟨_,_,q,f,_⟩ := Repair.generation h
    obtain ⟨_,rfl⟩ := independent rfl f
    obtain ⟨_,_,rfl⟩ := carry (q.trans r)
    exact ⟨_,_,_,rfl⟩
  | succ i ih =>
    obtain ⟨_,_,l,h,_⟩ := Repair.generation g
    obtain ⟨_,_,eq,_,r⟩ := l.pi_inv
    cases eq
    obtain ⟨_,_,f,_,q⟩ := Pair.appInv h
    obtain ⟨_,k⟩ := (PairWitness.Stages.constituents i).1
    rw [NormalTelescope.closedRen k] at f
    obtain ⟨_,_,_,eq⟩ := ih f
    cases eq
    have z := q.trans r
    rw [inst,sub,sub_ren_succ] at z
    obtain ⟨_,_,rfl⟩ := carry z
    exact ⟨_,_,_,rfl⟩

private theorem rawH (k : R P [s] b s) (g : R P Γ (H i) T) : R P Γ (worker i b) T := by
  induction i generalizing Γ T with
  | zero =>
    obtain ⟨_,_,r,x,p⟩ := Repair.generation g
    obtain ⟨_,_,l,u,q⟩ := Repair.generation x
    obtain ⟨_,_,j,f,t⟩ := Repair.generation u
    obtain ⟨_,_,h,a,d⟩ := Pair.appInv f
    obtain ⟨_,_,path,z,v⟩ := Repair.generation h
    cases productType z
    have w : R P (s :: diag (var 1) :: app (sigma (var 0)) delta :: U :: Γ) b s := by
      have m := transport k (σ := var) (Δ := s :: _)
        ⟨valid z,by intro _ _ n; cases n with
                    | zero => exact (valid z).vars .zero
                    | succ n => cases n⟩
      rwa [sub_id] at m
    exact .reduce rfl (.abs (.reduce rfl (.abs (.reduce rfl (.abs
      (.reduce rfl (.app (.reduce rfl (.abs w v) path) a) d) t) j) q) l) p) r
  | succ i ih =>
    obtain ⟨_,_,r,h,p⟩ := Repair.generation g
    obtain ⟨_,_,f,a,d⟩ := Pair.appInv h
    obtain ⟨_,u⟩ := (PairWitness.Stages.constituents i).2
    rw [NormalTelescope.closedRen u] at f
    rw [worker,plus,NormalTelescope.closedRen (ih u)]
    exact .reduce rfl (.abs (.reduce rfl (.app (ih f) a) d) p) r

theorem typed (i : Nat) (k : R P [s] b s) : R P [] (loop i b) s := by
  obtain ⟨_,_,j,x,r⟩ := Pair.appInv (PairWitness.Stages.typed i)
  obtain ⟨_,_,f,y,l⟩ := Pair.appInv j
  obtain ⟨_,_,z,_,p⟩ := Pair.appInv f
  obtain ⟨_,_,_,eq⟩ := rawC z
  cases eq
  rw [inst,sub,sub_ren_succ] at p
  obtain ⟨_,_,eq⟩ := carry p
  cases eq
  rw [sh,inst_ren_succ] at l
  have f' := Has.app f (rawH k y)
  rw [sh,inst_ren_succ] at f'
  exact .reduce rfl (.app (.reduce rfl f' l) x) r

section Control
open WeakHead (Step)
open PersistentSorting (Diverges)

private def active (t : Term) := (∃ A b, t = lam A b) ∨ ∃ y, Step t y

private theorem pull (r : Red t w) (h : active w) : active t := by
  induction r with
  | refl => exact h
  | trans _ _ i j => exact i (j h)
  | beta => exact .inr ⟨_,.root⟩
  | lam => exact .inl ⟨_,_,rfl⟩
  | pi =>
    rcases h with ⟨_,_,eq⟩ | ⟨_,k⟩
    · cases eq
    · cases k
  | app _ _ i _ =>
    have u := i (by
      rcases h with ⟨_,_,eq⟩ | ⟨_,k⟩
      · cases eq
      · cases k with
        | root => exact .inl ⟨_,_,rfl⟩
        | left l => exact .inr ⟨_,l⟩)
    rcases u with ⟨_,_,rfl⟩ | ⟨_,k⟩
    · exact .inr ⟨_,.root⟩
    · exact .inr ⟨_,.left k⟩

private theorem stays (g : Cell i (var 0) v) (j : Nat) :
    ∃ n w, Red (advance j v) w ∧ Cell n (var 0) w := by
  induction j generalizing i v with
  | zero => exact ⟨_,_,.refl,g⟩
  | succ j ih =>
    obtain ⟨w,f⟩ := cell (i+1) (var 0)
    have p : Red (dev v) w := g.next .refl (.start (.ax (t := ()) trivial)) f
    obtain ⟨_,_,l,c⟩ := ih f
    exact ⟨_,_,(advanceRed _ p).trans l,c⟩

/-- Beyond each reduct of the identity case there is a new, R-sorted
    call with a weak-head redex. -/
theorem live (i : Nat) (p : Red (loop i (var 0)) t) :
    ∃ n w, Red t w ∧ Cell n (var 0) w := by
  obtain ⟨_,f⟩ := cell i (var 0)
  have k : R P [s] (var 0) s := .start (.ax (t := ()) trivial)
  obtain ⟨_,l,r⟩ := ((Conv.red p).symm.trans (.red (f.path k))).join
  obtain ⟨j,h⟩ := Parallel.count r
  obtain ⟨_,_,q,g⟩ := stays f j
  exact ⟨_,_,l.trans ((Delay.bound h).trans q),g⟩

theorem diverges (i : Nat) : Diverges (loop i (var 0)) := by
  intro t p
  obtain ⟨_,_,l,g⟩ := live i p
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := g.parts
  rcases pull l (.inr ⟨_,.left (.left .root)⟩) with ⟨_,_,rfl⟩ | x
  · obtain ⟨_,_,eq,_⟩ := Root.fromLam l
    cases eq
  · exact x

theorem identityCase (i : Nat) : R P [] (loop i (var 0)) s ∧
    Diverges (loop i (var 0)) ∧ Cofinal P [] (loop i (var 0)) := by
  have k : R P [s] (var 0) s := .start (.ax (t := ()) trivial)
  refine ⟨typed i k,diverges i,?_⟩
  intro t p
  obtain ⟨_,_,l,g⟩ := live i p
  exact ⟨_,(),l,g.typed k⟩

theorem erases (i : Nat) : R P [] (loop i s) s ∧ Red (loop i s) s ∧
    Cofinal P [] (loop i s) := by
  have k : R P [s] s s := .wk (.ax trivial) (.ax (t := ()) trivial)
  obtain ⟨_,g⟩ := cell i s
  obtain ⟨_,f⟩ := cell (i+1) s
  have p : Red (loop i s) s :=
    (g.path k).trans ((tick _).trans (g.next .refl k f))
  refine ⟨typed i k,p,?_⟩
  intro y h
  exact ⟨_,(),NF.sort.down ((Conv.red h).symm.trans (.red p)),.ax trivial⟩

/-- Keep the recursive occurrence, and place an independently diverging
    call in the codomain. The open body itself has no normal form. -/
theorem nested (i j : Nat) :
    let B := pi (var 0) (loop j (var 0))
    FailedReturn.NoNormal B ∧ R P [] (loop i B) s ∧ Cofinal P [] (loop i B) := by
  obtain ⟨x,d,c⟩ := identityCase j
  have v : R P [s] (var 0) s := .start (.ax (t := ()) trivial)
  have z := (valid v).extend v
  refine ⟨?_,typed _ (.prod v (NormalTelescope.anywhere x z) trivial),recovery _ ?_⟩
  · intro t p n
    obtain ⟨_,_,rfl,_,q⟩ := p.pi_inv
    cases n with | pi _ u => exact d.noNormal q u
  · intro t p
    obtain ⟨_,_,rfl,l,q⟩ := p.pi_inv
    cases NF.var.frozen l
    obtain ⟨_,_,r,y⟩ := c q
    exact ⟨_,(),.pi .refl r,.prod v (NormalTelescope.anywhere y z) trivial⟩

end Control

section Copy
universe u
variable {S : Type u} {Q : Spec S} {e : S} {Δ : List (Tm S)} {m : Tm S}

/-- Uniformly changing the sort also covers nonfunctional extensions.
    This gives the distinguished sort e, without choosing another
    ordinary sort when several are available. -/
theorem transfer (ax : Q.ax e e) (ru : Q.rule e e e) (v : Valid Q .only Δ)
    (c : Conv m (copy e t)) (h : Cofinal P [] t) :
    ∀ ⦃y⦄, Red m y → ∃ z, Red y z ∧ R Q Δ z (sort e) := by
  intro y r
  obtain ⟨_,l,b⟩ := ((Conv.red r).symm.trans c).join
  obtain ⟨j,u⟩ := Parallel.count b
  have k := Delay.bound u
  rw [advanceCopy] at k
  obtain ⟨w,_,q,x⟩ := h (advances j t)
  have z : R Q [] (copy e w) (sort e) :=
    FiniteTable.translate (fun _ => e) (fun _ => ax) (fun _ => ru) x
  exact ⟨_,l.trans (k.trans (Guard.reduces _ q)),NormalTelescope.anywhere z v⟩

theorem transferLoop (ax : Q.ax e e) (ru : Q.rule e e e) (v : Valid Q .only Δ)
    (c : Conv m (copy e (loop i b))) (h : Cofinal P [s] b) :
    ∀ ⦃y⦄, Red m y → ∃ z, Red y z ∧ R Q Δ z (sort e) :=
  transfer ax ru v c (recovery i h)

end Copy

end FrontierResearch.LoopCofinal.Body
