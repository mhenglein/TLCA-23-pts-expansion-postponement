# A kernel test of the paired return

[Independent check](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7756956016) of [the candidate in §§113–115](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/d41ae9ee386f8871cbbf879b5440ee9317ca9a0a/notes/overnight-identity-r2.md#113-a-candidate-counterexample-in-the-one-sort-system). The blocks below, in order, are inputs to [replay.py](replay.py). Insert the definitions from [syntax.py](syntax.py) immediately after this first block. Close the namespace after the last test.

The question for the kernel is whether **every** reduct of a concrete closed product lacks **every** R assignment. This part can be checked separately from the positive typing by passing `--negative`. It implies the failure of historical EP given a single specific D derivation. The interpretation uses [the original rules](../../formal/FrontierResearch/Rules.lean).

```lean
import FrontierResearch.Delay

namespace FrontierResearch.Paired
open Tm Regular
open Delay (P)
abbrev Ty := Tm Unit
def e : Ty := sort ()

variable {Γ Δ : List Ty} {m m' a b f A B X T U W : Ty} {n j k i : Nat}
abbrev sh (X : Ty) := X.ren Nat.succ
```

## A bound stable under reducing the subject

Follow the operator at every application and the body at every lambda. Require that this path end at an older variable i. Starting from a bound X on its declaration, build a product at a lambda and project a literal product at application. This is the `Track` relation. Its input argument in each application is the written syntax, with no typing assumption. Substitution only has to send i to a variable. This lets us follow a beta step in the **subject** by a reduction of the **bound**. It makes no assertion of subject reduction for R.

Use an intentionally weaker set of proof requirements, `Tree`. Every R proof gives such a tree. No formation or domain premise that is discarded will be needed for the negative argument. Crucially the lambda rule retains the product premise. `Sup` allows the actual variable declaration to be any reduct of the bound at lookup. `assignment` is an alternative to the run on lists in (119).

```lean
/-- An older variable seen through only operators and lambda bodies.
    Track the output before any reductions on its assignment. -/
inductive Track : Nat → Ty → Ty → Ty → Prop where
  | start {i X : _} : Track i X (var i) X
  | abs {i X A b B : _} : Track (i+1) (sh X) b B → Track i X (lam A b) (pi A B)
  | app {i X f a A B : _} : Track i X f (pi A B) → Track i X (app f a) (B.inst a)

theorem Track.map (h : Track i X m T) (σ : Nat → Ty) (p : σ i = var j) :
    Track j (X.sub σ) (m.sub σ) (T.sub σ) := by
  induction h generalizing σ j with
  | start => rw [sub, p]; exact .start
  | abs _ ih =>
    apply Track.abs
    unfold sh
    rw [← sub_ren_succ]
    apply ih
    rw [lift, p]; rfl
  | app _ ih => rw [sub_inst]; exact .app (ih σ p)

theorem Track.step (h : Track i X m T) (r : Red m m') :
    ∃ U, Track i X m' U ∧ Red T U := by
  induction r generalizing i X T with
  | refl => exact ⟨_, h, .refl⟩
  | trans _ _ ih ij =>
    obtain ⟨_, v, a⟩ := ih h
    obtain ⟨_, w, b⟩ := ij v
    exact ⟨_, w, a.trans b⟩
  | @beta L u w =>
    cases h with
    | app t =>
      cases t with
      | abs d =>
        have r := d.map (j := i) (single w) rfl
        rw [show (sh X).sub (single w) = X from inst_ren_succ X w] at r
        exact ⟨_, r, .refl⟩
  | app l r ih _ =>
    cases h with
    | @app _ _ _ a D E u =>
      obtain ⟨_, w, p⟩ := ih u
      obtain ⟨_, _, rfl, _, q⟩ := p.pi_inv
      exact ⟨_, .app w, (q.sub (single _)).trans (Root.arg _ r)⟩
  | lam l _ _ ih =>
    cases h with
    | abs u =>
      obtain ⟨_, w, p⟩ := ih u
      exact ⟨_, .abs w, .pi l p⟩
  | pi => cases h

/-- Weaken R. Record a finite height bound and retain exactly the premises
    used below, allowing arbitrary assignments at sorts and products. -/
inductive Tree : Nat → List Ty → Ty → Ty → Prop where
  | srt {Γ T : _} : Tree 0 Γ e T
  | lookup {Γ i X T : _} : Lookup Γ i X → Red X T → Tree 0 Γ (var i) T
  | prod {n Γ A B T : _} : Tree n (A :: Γ) B e → Tree (n+1) Γ (pi A B) T
  | abs {n k Γ A b B T : _} : Tree n (A :: Γ) b B → Tree k Γ (pi A B) e →
      Red (pi A B) T → Tree (n+k+1) Γ (lam A b) T
  | app {n k Γ f a A B T : _} : Tree n Γ f (pi A B) → Tree k Γ a A →
      Red (B.inst a) T → Tree (n+k+1) Γ (app f a) T

theorem Tree.down (t : Tree n Γ m T) (r : Red T U) : Tree n Γ m U := by
  cases t with
  | srt => exact .srt
  | lookup l d => exact .lookup l (d.trans r)
  | prod h => exact .prod h
  | abs h a d => exact .abs h a (d.trans r)
  | app h a d => exact .app h a (d.trans r)

def Moves (Γ Δ : List Ty) (ρ : Nat → Nat) :=
  ∀ {j Y}, Lookup Γ j Y → Lookup Δ (ρ j) (Y.ren ρ)

theorem Moves.ext {ρ : Nat → Nat} (x : Moves Γ Δ ρ) (A : Ty) :
    Moves (A :: Γ) (A.ren ρ :: Δ) (under ρ) := by
  have eq (X : Ty) : (sh X).ren (under ρ) = sh (X.ren ρ) := by
    unfold sh; rw [ren_ren, ren_ren]; rfl
  intro j Y l
  cases l with
  | zero => rw [eq]; exact .zero
  | succ p => rw [eq]; exact .succ (x p)

theorem Tree.move (t : Tree n Γ m T) {ρ : Nat → Nat} (x : Moves Γ Δ ρ) :
    Tree n Δ (m.ren ρ) (T.ren ρ) := by
  induction t generalizing Δ ρ with
  | srt => exact .srt
  | lookup l d => exact .lookup (x l) (d.ren _)
  | prod _ ih => exact .prod (ih (x.ext _))
  | abs _ _ d ih ij => exact .abs (ih (x.ext _)) (ij x) (d.ren _)
  | app _ _ d ih ij =>
    have q := d.ren ρ
    rw [ren_inst] at q
    exact .app (ih x) (ij x) q

theorem relax (d : R P Γ m T) : ∃ n, Tree n Γ m T := by
  induction d with
  | ax => exact ⟨_, .srt⟩
  | start => exact ⟨_, .lookup .zero .refl⟩
  | wk _ _ ih _ => obtain ⟨_, h⟩ := ih; exact ⟨_, h.move (fun x => .succ x)⟩
  | prod _ _ _ _ ij => obtain ⟨_, h⟩ := ij; exact ⟨_, .prod h⟩
  | abs _ _ ih ij =>
    obtain ⟨_, h⟩ := ih
    obtain ⟨_, g⟩ := ij
    exact ⟨_, .abs h g .refl⟩
  | app _ _ ih ij =>
    obtain ⟨_, h⟩ := ih
    obtain ⟨_, g⟩ := ij
    exact ⟨_, .app h g .refl⟩
  | reduce _ _ d ih => obtain ⟨_, h⟩ := ih; exact ⟨_, h.down d⟩
  | conv bad => cases bad

def Sup (Γ : List Ty) (i : Nat) (X : Ty) :=
  ∃ V, Lookup Γ i V ∧ Red X V

theorem Sup.up (l : Sup Γ i X) (A : Ty) : Sup (A :: Γ) (i+1) (sh X) := by
  obtain ⟨_, p, q⟩ := l
  exact ⟨_, .succ p, q.ren _⟩

theorem sameLookup (a : Lookup Γ i A) (b : Lookup Γ i B) : A = B := by
  induction a generalizing B with
  | zero => cases b; rfl
  | succ _ j => cases b with | succ x => rw [j x]

theorem Track.out (h : Track i X m T) (l : Sup Γ i X) (t : Tree n Γ m U) :
    Red T U := by
  induction h generalizing n U Γ with
  | start =>
    obtain ⟨_, p, q⟩ := l
    cases t with
    | lookup y r => cases sameLookup p y; exact q.trans r
  | abs _ ih =>
    cases t with
    | abs y _ r => exact (Red.pi .refl (ih (l.up _) y)).trans r
  | app _ ih =>
    cases t with
    | app y _ r =>
      obtain ⟨_, _, eq, _, c⟩ := (ih l y).pi_inv
      cases eq
      exact (c.sub _).trans r

theorem assignment (h : Track i X m T) (l : Sup Γ i X)
    (r : Red m m') (t : Tree n Γ m' U) : Red T U := by
  obtain ⟨_, g, d⟩ := h.step r
  exact d.trans (g.out l t)
```

## Strict descent

A series consists of products, each containing a call on a lambda. The lambda body tracks the next product. Any typing of a reduct forces a strictly smaller tree for a reduct of the next product under two more variables.

```lean
theorem Track.up (h : Track i X m T) : Track (i+1) (sh X) (sh m) (sh T) := by
  unfold sh
  rw [ren_as_sub, ren_as_sub, ren_as_sub]
  exact h.map _ rfl

def tag (A b : Ty) := pi A (app (var 0) (lam e (sh (sh b))))

theorem tagShift (A b : Ty) : sh (tag A b) = tag (sh A) (sh b) := by
  change pi (sh A) (app (var 0) (lam e ((sh (sh b)).ren (under (under Nat.succ))))) = _
  unfold tag sh
  simp only [ren_ren]
  rfl

def Series (Γ : List Ty) (F : Nat → Ty) :=
  ∀ j, ∃ A b i X, F j = tag A b ∧ Sup Γ i X ∧ Track i X b (F (j+1))

variable {F : Nat → Ty}
theorem Series.up (h : Series Γ F) (E : Ty) : Series (E :: Γ) (fun n => sh (F n)) := by
  intro j
  obtain ⟨A,b,i,X,g,l,t⟩ := h j
  exact ⟨_, _, _, _, (congrArg sh g).trans (tagShift A b), l.up E, t.up⟩

theorem rigid {v : Ty} (g : Red (var i) v) : v = var i := by
  exact g.preserve (Q := fun t => t = var i) (by intro a b c p; subst a; cases p; rfl) rfl

theorem loss (h : Series Γ F) (r : Red (F j) m) (t : Tree n Γ m T) : False := by
  induction n using Nat.strongRecOn generalizing Γ F j m T with
  | ind k ih =>
    obtain ⟨A,b,i,X,g,l,c⟩ := h j
    rw [g] at r
    obtain ⟨Y,_,rfl,_,s⟩ := r.pi_inv
    obtain ⟨_,_,v,w,p⟩ := Root.fromApp s
    cases rigid v
    rcases p with eq | ⟨_,_,bad,_⟩
    · cases eq
      obtain ⟨L,_,rfl,_,u⟩ := Root.fromLam w
      cases t with
      | prod q =>
        cases q with
        | app _ a _ =>
          cases a with
          | abs z y _ =>
            cases y with
            | prod k =>
              have a := assignment c.up.up ((l.up Y).up L) u z
              exact ih _ (by omega) ((h.up Y).up L) a k
    · cases bad

theorem impossible (h : Series Γ F) (r : Red (F j) m) : ¬ R P Γ m T := by
  intro d
  obtain ⟨_, p⟩ := relax d
  exact loss h r p
```

## Two shifts on six arguments

The terminal bodies of the two telescopes read only the last four inputs. This is a substitution identity with arbitrary raw images. Each shift adds two lambdas and feeds two inputs to the old term. The same relation on six arguments persists.

```lean
abbrev Row := Ty → Ty → Ty → Ty → Ty
def Reads (Z : Ty) (g : Row) := ∀ σ, Z.sub σ = g (σ 3) (σ 2) (σ 1) (σ 0)

def chain (a b c d u v K : Ty) := pi a (pi b (pi c (pi d (pi u (pi v K)))))
def six (m p q h l c d : Ty) := app (app (app (app (app (app m p) q) h) l) c) d
def fill (K p q h l c d : Ty) :=
  ((((((K.sub (lift (lift (lift (lift (lift (single p))))))).sub (lift (lift (lift (lift (single q)))))).sub (lift (lift (lift (single h))))).sub
    (lift (lift (single l)))).sub (lift (single c))).sub (single d))

variable {K : Ty} {g : Row}
theorem Reads.fillEq (z : Reads K g) (p q h l c d : Ty) : fill K p q h l c d = g h l c d := by
  unfold fill
  rw [sub_sub K, sub_sub K, sub_sub K, sub_sub K, sub_sub K, z]
  change g (((((sh (sh (sh h))).sub (lift (lift (single l)))).sub (lift (single c))).inst d))
    (((sh (sh l)).sub (lift (single c))).inst d) ((sh c).inst d) d = _
  have pop (b a : Ty) : (b.ren Nat.succ).sub (single a) = b := inst_ren_succ b a
  simp only [sh, sub_ren_succ, inst_ren_succ, pop]

theorem Reads.unchanged (z : Reads K g) (σ : Nat → Ty)
    (p : σ 0 = var 0) (q : σ 1 = var 1) (r : σ 2 = var 2) (s : σ 3 = var 3) :
    K.sub σ = K := by
  rw [z, p, q, r, s, ← z var, sub_id]

theorem Reads.ren6 (z : Reads K g) : K.ren (under (under (under (under (under (under (Nat.succ))))))) = K := by
  rw [ren_as_sub]
  exact z.unchanged _ rfl rfl rfl rfl

def Six (i : Nat) (X m K : Ty) := ∃ a b c d u v, Track i X m (chain a b c d u v K)

theorem Six.up (s : Six i X m K) (z : Reads K g) : Six (i+1) (sh X) (sh m) K := by
  obtain ⟨a,b,c,d,u,v,t⟩ := s
  have y := t.up
  simp only [sh, chain, ren, z.ren6] at y
  exact ⟨_,_,_,_,_,_,y⟩

def wrap (A B x y m : Ty) := lam A (lam B (app (app (sh (sh m)) x) y))

theorem Track.feed (t : Track i X m (pi A B)) (a : Ty) :
    Track i X (Tm.app m a) (B.inst a) := .app t

theorem Six.wrap (s : Six i X m K) (z : Reads K g) (A B x y : Ty) :
    Six i X (Paired.wrap A B x y m) K := by
  obtain ⟨a,b,c,d,u,v,t⟩ := (s.up z).up z
  have j := (t.feed x).feed y
  have e1 : K.sub (lift (lift (lift (lift (lift (single x)))))) = K := z.unchanged _ rfl rfl rfl rfl
  have e2 : K.sub (lift (lift (lift (lift (single y))))) = K := z.unchanged _ rfl rfl rfl rfl
  simp only [inst, sub, e1, e2] at j
  exact ⟨A,B,_,_,_,_,.abs (.abs j)⟩

theorem Six.run (s : Six i X m K) (z : Reads K g) (p q h l c d : Ty) :
    Track i X (six m p q h l c d) (g h l c d) := by
  obtain ⟨_,_,_,_,_,_,t⟩ := s
  rw [← z.fillEq p q]
  exact (((((t.feed p).feed q).feed h).feed l).feed c).feed d

def fun6 (a b c d u v K : Ty) := lam a (lam b (lam c (lam d (lam u (lam v K)))))

theorem compute6 (z : Reads K g) (a b c d u v p q h l w r : Ty) :
    Red (six (fun6 a b c d u v K) p q h l w r) (g h l w r) := by
  rw [← z.fillEq p q]
  apply Red.trans (.app (.app (.app (.app (.app .beta .refl) .refl) .refl) .refl) .refl)
  apply Red.trans (.app (.app (.app (.app .beta .refl) .refl) .refl) .refl)
  apply Red.trans (.app (.app (.app .beta .refl) .refl) .refl)
  apply Red.trans (.app (.app .beta .refl) .refl)
  apply Red.trans (.app .beta .refl)
  exact .beta
```

## Instantiation on the candidate

Prove the required substitution identities by a bound on free indices. The formulae for the rows are checked against the literal generated syntax. Each of the six domain references is an actual node of that syntax. The kernel checks the exact constructor equalities at the uses of `compute6` and `Track.start`.

```lean
def width : Ty → Nat
  | var i => i+1
  | sort _ => 0
  | app m n => max (width m) (width n)
  | lam A b | pi A b => max (width A) (width b - 1)

theorem scope (m : Ty) (σ τ : Nat → Ty) (w : ∀ i, i < width m → σ i = τ i) :
    m.sub σ = m.sub τ := by
  induction m generalizing σ τ with
  | var n => exact w n (Nat.lt_succ_self n)
  | sort => rfl
  | app f a l r =>
    rw [sub, sub, l σ τ (fun i h => w i (Nat.lt_of_lt_of_le h (Nat.le_max_left _ _))),
      r σ τ (fun i h => w i (Nat.lt_of_lt_of_le h (Nat.le_max_right _ _)))]
  | lam A b l r | pi A b l r =>
    simp only [width] at w
    rw [sub, sub, l σ τ (fun i h => w i (Nat.lt_of_lt_of_le h (Nat.le_max_left _ _)))]
    have v : b.sub (lift σ) = b.sub (lift τ) := by
      apply r
      intro i h
      cases i with
      | zero => rfl
      | succ j => rw [lift, lift, w j (by omega)]
    rw [v]

theorem frozen (m : Ty) (h : width m = 0) (σ : Nat → Ty) : m.sub σ = m := by
  have u := scope m σ var (by rw [h]; intro i p; exact (Nat.not_lt_zero i p).elim)
  exact u.trans (sub_id m)

theorem two (m : Ty) (h : width m ≤ 2) (σ : Nat → Ty) :
    m.sub (lift (lift σ)) = m := by
  have u := scope m (lift (lift σ)) var (by
    intro i p
    have z : i = 0 ∨ i = 1 := by omega
    rcases z with rfl|rfl <;> rfl)
  exact u.trans (sub_id m)

def plus (h : Ty) := wrap highU (app highV (var 0)) highX highZ h
def bump (m : Ty) := wrap lowP lowQ (plus (var 1)) (plus (var 0)) m

def result (T b : Ty) := tag (pi (pi e (sh T)) e) b
def leftRow (h l c d : Ty) := result
    (six h bigO bigO1 (plus h) (plus l) c d)
    (six l bigO bigO1 (plus h) (plus l) c d)
def rightRow (y r c d : Ty) := result
    (six c bigD bigD1 y r (bump c) (bump d))
    (six d bigD bigD1 y r (bump c) (bump d))

theorem plusSub (m : Ty) (σ : Nat → Ty) : (plus m).sub σ = plus (m.sub σ) := by
  have u := frozen highU (by rfl)
  have v := frozen highV (by rfl)
  have x := two highX (by decide)
  have z := two highZ (by decide)
  simp only [plus, wrap, sub, sh, sub_ren_succ, u, v, x, z]
  rfl

theorem bumpSub (m : Ty) (σ : Nat → Ty) : (bump m).sub σ = bump (m.sub σ) := by
  have p := frozen lowP (by rfl)
  have q : lowQ.sub (lift σ) = lowQ := by
    have l : width lowQ = 1 := by rfl
    have u := scope lowQ (lift σ) var (by
      intro i h
      rw [l] at h
      have : i = 0 := by omega
      cases this; rfl)
    exact u.trans (sub_id lowQ)
  simp only [bump, wrap, sub, sh, sub_ren_succ, p, q, plusSub]
  rfl

theorem resultSub (T b : Ty) (σ : Nat → Ty) :
    (result T b).sub σ = result (T.sub σ) (b.sub σ) := by
  simp only [result, tag, sh, sub, sub_ren_succ]
  rfl

theorem asLeft : leftRow (var 3) (var 2) (var 1) (var 0) = codC := by
  have o := frozen bigO (by rfl)
  have g := frozen bigO1 (by rfl)
  simp only [leftRow, result, tag, sh, ren_as_sub, six, sub, o, g, plusSub]
  rfl

theorem asRight : rightRow (var 3) (var 2) (var 1) (var 0) = codH := by
  have o := frozen bigD (by rfl)
  have g := frozen bigD1 (by rfl)
  simp only [rightRow, result, tag, sh, ren_as_sub, six, sub, o, g, bumpSub]
  rfl

theorem leftRead : Reads codC leftRow := by
  intro σ
  rw [← asLeft]
  unfold leftRow
  rw [resultSub]
  have o := frozen bigO (by rfl)
  have g := frozen bigO1 (by rfl)
  simp only [six, sub, o, g, plusSub]

theorem rightRead : Reads codH rightRow := by
  intro σ
  rw [← asRight]
  unfold rightRow
  rw [resultSub]
  have o := frozen bigD (by rfl)
  have g := frozen bigD1 (by rfl)
  simp only [six, sub, o, g, bumpSub]

theorem first : Red seedT (leftRow progH (var 0) (bump progC) (bump (var 1))) := by
  have q : six progC bigD bigD1 progH (var 0) (bump progC) (bump (var 1)) = seedT := by
    have c : sh progC = progC := by
      unfold sh
      rw [ren_as_sub, frozen progC (by rfl)]
    unfold bump wrap
    rw [c, c]
    rfl
  rw [← q]
  exact compute6 leftRead leftDomain1 leftDomain2 leftDomain3 leftDomain4 leftDomain5 leftDomain6
    bigD bigD1 progH (var 0) (bump progC) (bump (var 1))
```

## Exclusion of both endings

The state alternates between the two rows and stores just four terms. The first stage here is F₁ of the candidate. Its product closure `counter` is reached by six contractions in `seedClosed`. The negative theorem quantifies over arbitrary compatible reductions, including those reducing the declarations, and over all assigned types. No premise asserts legality of a later stage. For the positive side the sole remaining input of `reduceTarget` is a D typing of the finite closed seed at the sole sort.

```lean
inductive State where
  | left (h l c d : Ty)
  | right (y r c d : Ty)

def State.value : State → Ty
  | left h l c d => leftRow h l c d
  | right y r c d => rightRow y r c d

def State.valid : State → Prop
  | left _ l _ d | right _ l _ d => Six 0 declH l codH ∧ Six 1 declC d codC

def State.next : State → State
  | left h l c d => right (plus h) (plus l) c d
  | right y r c d => left y r (bump c) (bump d)

theorem State.preserve (s : State) (h : s.valid) : s.next.valid := by
  cases s with
  | left => exact ⟨h.1.wrap rightRead _ _ _ _, h.2⟩
  | right => exact ⟨h.1, h.2.wrap leftRead _ _ _ _⟩

theorem State.gives (s : State) (v : s.valid) (l : Sup Γ 0 declH) (d : Sup Γ 1 declC) :
    ∃ A b i X, s.value = tag A b ∧ Sup Γ i X ∧ Track i X b s.next.value := by
  cases s with
  | left h u c w =>
    exact ⟨_,_,_,_,rfl,l,v.1.run rightRead bigO bigO1 (plus h) (plus u) c w⟩
  | right y r c w =>
    exact ⟨_,_,_,_,rfl,d,v.2.run leftRead bigD bigD1 y r (bump c) (bump w)⟩

def initial := State.left progH (var 0) (bump progC) (bump (var 1))

theorem initialOK : initial.valid := by
  have r : Six 0 declH (var 0) codH :=
    ⟨rightDomain1, rightDomain2, rightDomain3, rightDomain4, rightDomain5, rightDomain6,
      Track.start⟩
  have l : Six 1 declC (var 1) codC :=
    ⟨leftDomain1, leftDomain2, leftDomain3, leftDomain4, leftDomain5, leftDomain6, Track.start⟩
  exact ⟨r, l.wrap leftRead _ _ _ _⟩

def stage : Nat → State
  | 0 => initial
  | n+1 => (stage n).next

theorem stageOK (n : Nat) : (stage n).valid := by
  induction n with
  | zero => exact initialOK
  | succ k h => exact (stage k).preserve h

def frames (n : Nat) := (stage n).value

theorem forever (d : Sup Γ 1 declC) (l : Sup Γ 0 declH) : Series Γ frames :=
  fun n => (stage n).gives (stageOK n) l d

def counter := pi declC (pi declH (frames 0))

theorem reaches : Red seedClosed counter := .pi .refl (.pi .refl first)

theorem stillClosed (m : Ty) (p : width m = 0) : sh m = m := by
  unfold sh
  rw [ren_as_sub, frozen m p]

theorem negative (r : Red counter m) : ¬ R P [] m T := by
  intro t
  obtain ⟨_, q⟩ := relax t
  obtain ⟨X,_,rfl,p,z⟩ := r.pi_inv
  obtain ⟨Y,_,rfl,u,w⟩ := z.pi_inv
  have l : Sup [Y,X] 0 declH := by
    have h := u.ren Nat.succ
    rw [← show sh declH = declH from stillClosed declH (by rfl)]
    exact ⟨_, .zero, h⟩
  have d : Sup [Y,X] 1 declC := by
    have h : Red (sh (sh declC)) (sh (sh X)) := (p.ren _).ren _
    rw [stillClosed declC (by rfl), stillClosed declC (by rfl)] at h
    exact ⟨_, .succ .zero, h⟩
  cases q with
  | prod x =>
    cases x with
    | prod y => exact loss (forever d l) w y

theorem noEnding (m T : Ty) (r : Red counter m) : ¬ Final P [] m T := by
  rintro (u | ⟨_,_,u,_,_⟩) <;> exact negative r u

theorem reduceTarget (t : D P [] seedClosed e) : ¬ EP P := by
  intro ep
  exact noEnding counter e .refl (ep [] counter e (Subject.reduction t reaches))
```
