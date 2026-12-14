import FrontierResearch.WrappedCalls.Frames
import FrontierResearch.NormalTelescope

/-! Reify a finite head computation against an infinite sequence
    of actual inputs. The symbolic computation remembers only
    finitely many demands on the sequence. -/
namespace FrontierResearch.Packet
open Tm HeadFrame TwinStream WeakHead Regular
universe u
variable {S : Type u} {P : Spec S} {s : S} {Γ : List (Tm S)}
  {m t w x y z A B F a b f : Tm S} {σ τ : Nat → Tm S} {ρ : Nat → Nat}

def Moves (x y : Tm S) := ∃ v, Step x v ∧ Head v y

theorem Moves.left (h : Moves x y) (a : Tm S) : Moves (app x a) (app y a) := by
  obtain ⟨_,k,l⟩ := h
  exact ⟨_,.left k,l.left a⟩

theorem Moves.head (h : Moves x y) : Head x y := by
  obtain ⟨_,k,l⟩ := h
  exact .cons k l

theorem Moves.isApp (h : Moves x y) : ∃ f a, x = app f a := by
  obtain ⟨_,k,_⟩ := h
  cases k <;> exact ⟨_,_,rfl⟩

/-- Agreement with a finite initial part of the proposed recursion. -/
def Until (F : Tm S) (n : Nat) (σ : Nat → Tm S) :=
  ∀ i, i < n → Head (σ i) (app F (σ (i+1)))

def Trace (F m t : Tm S) :=
  ∃ n, ∀ τ, Until F n τ → Head (m.sub τ) (t.sub τ)

theorem Trace.trans (h : Trace F m x) (g : Trace F x t) : Trace F m t := by
  obtain ⟨n,h⟩ := h
  obtain ⟨k,g⟩ := g
  exact ⟨max n k,fun τ u => (h τ (fun i l => u i (by omega))).trans
    (g τ fun i l => u i (by omega))⟩

theorem Trace.left (h : Trace F m t) (a : Tm S) : Trace F (app m a) (app t a) := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,fun τ u => (h τ u).left _⟩

def Stream (F : Tm S) (σ : Nat → Tm S) :=
  ∀ i, Moves (σ i) (app F (σ (i+1)))

/-- The symbolic steps are also valid with distinct variables
    of one carrier type. Only the expression in function position
    changes when a variable unfolds. -/
structure Certified (F m t : Tm S) : Prop where
  run : Trace F m t
  typed : ∃ n, ∀ {P : Spec S} {Γ A V}, D P Γ F (pi A (A.ren Nat.succ)) →
    (∀ j, j ≤ n → Lookup Γ j A) → D P Γ m V → D P Γ t V

private theorem rebuild (v : D P Γ m x) (w : D P Γ x (sort s))
    (c : Conv x y) (d : D P Γ z y) : D P Γ m y := by
  rcases regular d with ⟨u,rfl⟩ | ⟨_,q⟩
  · obtain ⟨_,h,l⟩ := c.join
    rw [l.fromSort] at h
    exact .conv rfl v (Subject.reduction w h) c
  · exact .conv rfl v q c

theorem Certified.trans (h : Certified F m x) (g : Certified F x t) :
    Certified F m t := by
  obtain ⟨n,l⟩ := h.typed
  obtain ⟨k,r⟩ := g.typed
  refine ⟨h.run.trans g.run,max n k,?_⟩
  intro P Γ A V d p a
  exact r d (fun i j => p i (by omega)) (l d (fun i j => p i (by omega)) a)

theorem Certified.left (h : Certified F m t) (a : Tm S) :
    Certified F (app m a) (app t a) := by
  obtain ⟨n,l⟩ := h.typed
  refine ⟨h.run.left a,n,?_⟩
  intro P Γ A V d p z
  cases Uniqueness.view z with
  | app q y c =>
    rcases regular q with ⟨_,bad⟩ | ⟨_,w⟩
    · cases bad
    obtain ⟨_,b⟩ := codomain w
    exact rebuild (.app (l d p q) y) (instantiate b y) c z

theorem Certified.next (c : ∀ τ, F.sub τ = F) (i : Nat) :
    Certified F (var i) (app F (var (i+1))) := by
  refine ⟨⟨i+1,?_⟩,i+1,?_⟩
  · intro τ u
    rw [sub,sub,c]
    exact u i (by omega)
  · intro P Γ A V d p z
    have q := Has.app d ((valid d).vars (p (i+1) (by omega)))
    rw [inst_ren_succ] at q
    rcases regular d with ⟨_,bad⟩ | ⟨_,w⟩
    · cases bad
    obtain ⟨_,a⟩ := domain w
    cases Uniqueness.view z with
    | varAt k e =>
      cases Uniqueness.lookupEq k (p i (by omega))
      exact rebuild q a e z

private theorem advance (closed : ∀ τ, F.sub τ = F) (g : Stream F σ)
    (d : Step (m.sub σ) y) : ∃ z, Moves (m.sub σ) (z.sub σ) ∧ Certified F m z := by
  induction m generalizing y with
  | var i =>
    refine ⟨app F (var (i+1)),?_,Certified.next closed i⟩
    rw [sub,sub,closed]
    exact g i
  | sort | lam | pi => cases d
  | app f a ih _ =>
    rw [sub] at d
    generalize u : f.sub σ = v at d
    cases d with
    | left k =>
      rw [← u] at k
      obtain ⟨z,l,h⟩ := ih k
      exact ⟨app z a,l.left (a.sub σ),h.left a⟩
    | root =>
      cases f with
      | var i =>
        obtain ⟨_,_,l⟩ := (g i).isApp
        rw [sub,l] at u
        cases u
      | lam L b =>
        refine ⟨b.inst a,?_,⟨0,?_⟩,0,?_⟩
        · rw [sub_inst]
          exact ⟨_,.root,.nil⟩
        · intro τ _
          rw [sub_inst]
          exact .cons .root .nil
        · intro _ _ _ _ _ _ t
          exact Subject.reduction t .beta
      | _ => cases u

private theorem stops (d : Head m (pi A B)) : Acc (fun n t => Step t n) m := by
  generalize h : pi A B = w at d
  induction d with
  | nil => cases h; exact .intro _ (by intro a p; cases p)
  | cons p _ ih =>
    apply Acc.intro
    intro t q
    have eq {m a b : Tm S} (p : Step m a) (q : Step m b) : a = b := by
      induction p generalizing b with
      | root => cases q with | root => rfl | left j => cases j
      | left k i => cases q with | root => cases k | left j => rw [i j]
    cases eq p q
    exact ih h

private theorem strong (k : Acc (fun n t => Step t n) x) :
    ∀ y, Head x y → Acc (fun n t => Moves t n) y := by
  induction k with
  | intro x _ ih =>
    intro y h
    cases h with
    | nil =>
      apply Acc.intro
      rintro t ⟨z,s,l⟩
      exact ih _ s t l
    | cons p q => exact ih _ p _ q

private theorem go (closed : ∀ τ, F.sub τ = F) (g : Stream F σ)
    {v : Tm S} (k : Acc (fun n t => Moves t n) v) (h : Head v (pi A B))
    (d : m.sub σ = v) : ∃ L U, Certified F m (pi L U) := by
  induction k generalizing m with
  | intro v _ ih =>
    subst v
    generalize j : m.sub σ = a at h
    cases h with
    | nil =>
      cases m with
      | pi X Y => exact ⟨X,Y,⟨0,fun _ _ => .nil⟩,0,fun _ _ t => t⟩
      | var i =>
        obtain ⟨_,_,r⟩ := (g i).isApp
        rw [sub,r] at j
        cases j
      | _ => cases j
    | cons s h =>
      rw [← j] at s
      obtain ⟨z,⟨w,p,q⟩,t⟩ := advance closed g s
      have y := WrappedCalls.Descent.suffix (.cons p q) (.cons s h)
      obtain ⟨L,U,r⟩ := ih _ ⟨w,p,q⟩ (m := z) y rfl
      exact ⟨_,_,t.trans r⟩

theorem reifyTyped (closed : ∀ τ, F.sub τ = F) (g : Stream F σ)
    (h : Head (m.sub σ) (pi A B)) : ∃ L U, Certified F m (pi L U) :=
  go closed g (strong (stops h) _ .nil) h rfl

theorem reify (closed : ∀ τ, F.sub τ = F) (g : Stream F σ)
    (h : Head (m.sub σ) (pi A B)) : ∃ L U, Trace F m (pi L U) := by
  obtain ⟨L,U,k⟩ := reifyTyped closed g h
  exact ⟨L,U,k.run⟩

/-- A first-product observation contains a second copy of the
    observer one position later in the stream. -/
abbrev up (m : Tm S) := (m.ren Nat.succ).ren Nat.succ
def suffix (σ : Nat → Tm S) (i : Nat) := fun j => σ (i+j)

def Returns (σ : Nat → Tm S) (ρ : Nat → Nat) (m : Tm S) (s : S) :=
  ∀ i, ∃ A Z Y, Head (m.sub (suffix σ (ρ i)))
    (frame s A Z (up (m.sub (suffix σ (ρ i + 1)))) Y)

theorem Stream.suffixes (d : Stream F σ) (i : Nat) : Stream F (suffix σ i) :=
  fun j => d (i+j)

theorem Stream.test (d : Stream F σ) {n} (i : Nat) : Until F n (suffix σ i) :=
  fun j _ => ((d.suffixes i) j).head

def Bare (σ : Nat → Tm S) :=
  ∀ i, σ i = var i ∨ ∃ f a, σ i = app f a ∧ 0 < mass a

theorem Stream.bareSuffix (g : Stream F σ) (b : Bare σ) (k : Nat) : Bare (suffix σ k) := by
  intro i
  rcases b (k+i) with l | t
  · obtain ⟨_,_,u⟩ := (g (k+i)).isApp
    cases l.symm.trans u
  · exact .inr t

theorem Bare.up (h : Bare σ) : Bare (lift σ) := by
  rintro (_|i)
  · exact .inl rfl
  · rcases h i with v|⟨f,a,p,d⟩
    · exact .inl (by rw [lift,v]; rfl)
    · right
      rw [lift,p,ren]
      exact ⟨_,_,rfl,by rw [renameMass]; exact d⟩

private theorem piInv (h : Bare σ) (q : m.sub σ = pi A B) :
    ∃ a b, m = pi a b ∧ a.sub σ = A ∧ b.sub (lift σ) = B := by
  cases m with
  | var i =>
    rcases h i with p | ⟨_,_,p,_⟩ <;> rw [sub,p] at q <;> cases q
  | pi a b => exact ⟨_,_,rfl,Tm.pi.inj q⟩
  | _ => cases q

private theorem lamInv (h : Bare σ) (q : m.sub σ = lam A B) :
    ∃ a b, m = lam a b ∧ a.sub σ = A ∧ b.sub (lift σ) = B := by
  cases m with
  | var i =>
    rcases h i with p | ⟨_,_,p,_⟩ <;> rw [sub,p] at q <;> cases q
  | lam a b => exact ⟨_,_,rfl,Tm.lam.inj q⟩
  | _ => cases q

private theorem appInv (h : Bare σ) (q : m.sub σ = app f a) (l : mass a = 0) :
    ∃ g b, m = app g b ∧ g.sub σ = f ∧ b.sub σ = a := by
  cases m with
  | var i =>
    rcases h i with p | ⟨_,_,p,k⟩
    · rw [sub,p] at q; cases q
    · rw [sub,p] at q; cases q; omega
  | app x y => exact ⟨_,_,rfl,Tm.app.inj q⟩
  | _ => cases q

private theorem atom (h : Bare σ) (q : m.sub σ = t) (l : mass t = 0) :
    m = t := by
  subst t
  cases m with
  | var i =>
    rcases h i with p | ⟨_,_,p,k⟩
    · exact p.symm
    · rw [sub,p,mass] at l; omega
  | sort => rfl
  | _ => rw [sub,mass] at l; omega

private theorem toSpine (h : Bare σ) (q : m.sub (lift σ) = app (var 0) a) :
    ∃ b, m = app (var 0) b ∧ b.sub (lift σ) = a := by
  cases m with
  | var i =>
    cases i with
    | zero => cases q
    | succ i =>
      rw [sub,lift] at q
      cases p : σ i with
      | app f x =>
        rw [p,ren] at q
        have y := (Tm.app.inj q).1
        cases f <;> cases y
      | _ => rw [p] at q; cases q
  | app f b =>
    obtain ⟨r,k⟩ := Tm.app.inj q
    exact ⟨b,by rw [atom h.up r rfl],k⟩
  | _ => cases q

theorem reflect (h : Bare σ) (q : m.sub σ = frame s A B x y) :
    ∃ a b c d, m = frame s a b c d ∧ c.sub (lift (lift σ)) = x := by
  obtain ⟨a,_,rfl,_,l₁⟩ := piInv h q
  obtain ⟨b,_,rfl,_,l₂⟩ := piInv h.up l₁
  obtain ⟨_,rfl,l₃⟩ := toSpine h.up l₂
  obtain ⟨c,_,rfl,t,l₄⟩ := lamInv h.up.up l₃
  obtain ⟨_,_,rfl,l₅,u⟩ := appInv h.up.up.up l₄ rfl
  cases atom h.up.up.up u rfl
  obtain ⟨_,_,rfl,l₆,v⟩ := appInv h.up.up.up l₅ rfl
  cases atom h.up.up.up v rfl
  obtain ⟨d,_,rfl,_,l₇⟩ := lamInv h.up.up.up l₆
  cases atom h.up.up.up.up l₇ rfl
  exact ⟨a,b,c,d,rfl,t⟩

/-- Between two observations, a whole varying state grows faster
    than its right child. Neither child can be replaced by a
    complete state of smaller positive growth. -/
structure Separate (ψ : Nat → Nat → Tm S) : Prop where
  diff : ∀ {j k}, ψ 0 j = ψ 0 k → j = k
  part : ∀ j, (∀ i, ψ i j = var j) ∨
    ∃ f a g b, ψ 0 j = app f a ∧ ψ 1 j = app g b ∧ mass a < mass b ∧
      ∀ k, mass (ψ 0 k) = mass (ψ 1 k) ∨ mass (ψ 0 k) + mass b < mass (ψ 1 k) + mass a

theorem Separate.up {ψ : Nat → Nat → Tm S} (d : Separate ψ) :
    Separate (fun i => lift (ψ i)) where
  diff := by
    rintro (_|j) (_|k) u
    · rfl
    · change var 0 = (_ : Tm S).ren Nat.succ at u
      cases p : ψ 0 k <;> rw [p] at u <;> cases u
    · change (_ : Tm S).ren Nat.succ = var 0 at u
      cases p : ψ 0 j <;> rw [p] at u <;> cases u
    · simp only [lift] at u
      have m := congrArg (fun m => m.ren Nat.pred) u
      change ((ψ 0 j).ren Nat.succ).ren Nat.pred = ((ψ 0 k).ren Nat.succ).ren Nat.pred at m
      rw [Thin.lower,Thin.lower] at m
      exact congrArg Nat.succ (d.diff m)
  part := by
    rintro (_|j)
    · exact .inl (fun _ => rfl)
    · rcases d.part j with r | t
      · exact .inl (fun i => by rw [lift,r]; rfl)
      · right
        obtain ⟨f,a,g,b,h,v,l,p⟩ := t
        refine ⟨f.ren Nat.succ,a.ren Nat.succ,g.ren Nat.succ,b.ren Nat.succ,
          by rw [lift,h]; rfl,by rw [lift,v]; rfl,by rwa [renameMass,renameMass],?_⟩
        rintro (_|k)
        · exact .inl rfl
        · simp only [lift,renameMass]
          exact p k

theorem gap (m : Tm S) {l r : Nat} (z : l < r)
    (h : ∀ i, mass (σ i) = mass (τ i) ∨ mass (σ i) + r < mass (τ i) + l) :
    mass (m.sub σ) = mass (m.sub τ) ∨ mass (m.sub σ) + r < mass (m.sub τ) + l := by
  have under {σ τ : Nat → Tm S}
      (p : ∀ i, mass (σ i) = mass (τ i) ∨ mass (σ i) + r < mass (τ i) + l) :
      ∀ i, mass (lift σ i) = mass (lift τ i) ∨
        mass (lift σ i) + r < mass (lift τ i) + l := by
    rintro (_|i)
    · exact .inl rfl
    · rw [lift,lift,renameMass,renameMass]
      exact p i
  induction m generalizing σ τ with
  | var i => exact h i
  | sort => exact .inl rfl
  | app a b i j =>
    specialize i h
    specialize j h
    simp only [sub,mass]
    omega
  | pi a b i j | lam a b i j =>
    specialize i h
    specialize j (under h)
    simp only [sub,mass]
    omega

variable {ψ : Nat → Nat → Tm S}

private theorem Separate.varOnly (d : Separate ψ) {j : Nat}
    (h : ∀ i, ψ i j = m.sub (ψ i)) : var j = m := by
  cases m with
  | var k => exact congrArg var (d.diff (h 0))
  | app a b =>
    rcases d.part j with r | ⟨_,x,_,y,u,v,l,p⟩
    · have q := (r 0).symm.trans (h 0)
      cases q
    · have f := (Tm.app.inj (u.symm.trans (h 0))).2
      have g := (Tm.app.inj (v.symm.trans (h 1))).2
      have s := gap b l p
      rw [← f,← g] at s
      omega
  | _ =>
    rcases d.part j with r | ⟨_,_,_,_,u,_⟩
    · have p := (r 0).symm.trans (h 0)
      cases p
    · have p := u.symm.trans (h 0)
      cases p

private theorem combine (f : Tm S → Tm S → Tm S) (g : a = x) (k : b = y) :
    f a b = f x y := by rw [g,k]

theorem Separate.inj (d : Separate ψ) (h : ∀ i, m.sub (ψ i) = t.sub (ψ i)) :
    m = t := by
  induction m generalizing ψ t with
  | var i => exact d.varOnly h
  | sort =>
    cases t with
    | var j => exact (d.varOnly (fun i => (h i).symm)).symm
    | sort => exact h 0
    | _ => cases h 0
  | app m a x y =>
    cases t with
    | var j => exact (d.varOnly (fun i => (h i).symm)).symm
    | app =>
      exact combine app (x d fun i => (Tm.app.inj (h i)).1)
        (y d fun i => (Tm.app.inj (h i)).2)
    | _ => cases h 0
  | lam m a x y =>
    cases t with
    | var j => exact (d.varOnly (fun i => (h i).symm)).symm
    | lam =>
      exact combine lam (x d fun i => (Tm.lam.inj (h i)).1)
        (y d.up fun i => (Tm.lam.inj (h i)).2)
    | _ => cases h 0
  | pi m a x y =>
    cases t with
    | var j => exact (d.varOnly (fun i => (h i).symm)).symm
    | pi =>
      exact combine pi (x d fun i => (Tm.pi.inj (h i)).1)
        (y d.up fun i => (Tm.pi.inj (h i)).2)
    | _ => cases h 0

def Independent (F : Tm S) := ∀ τ, F.sub τ = F

/-- The endpoint can be recovered *before* plugging the actual
    stream into the symbolic computation. -/
theorem symbolic (c : Independent F) (g : Stream F σ) (p : Bare σ)
    (j : Separate (fun i => suffix σ (ρ i))) (q : Returns σ ρ m s) :
    ∃ A Z Y, Trace F m (frame s A Z (up (m.ren Nat.succ)) Y) := by
  obtain ⟨A,Z,Y,h⟩ := q 0
  obtain ⟨L,U,n,l⟩ := reify c (g.suffixes (ρ 0)) h
  have hs := g.bareSuffix p (ρ 0)
  have u := same (l _ (g.test (ρ 0))) h
    (show (pi L U).sub (suffix σ (ρ 0)) = pi _ _ from rfl) rfl
  obtain ⟨a,b,x,y,r,_⟩ := reflect hs u
  rw [r] at l
  have e : x = up (m.ren Nat.succ) := by
    apply j.up.up.inj
    intro i
    obtain ⟨_,_,_,t⟩ := q i
    have r := same (l _ (g.test (ρ i))) t rfl rfl
    have e := (Tm.lam.inj (Tm.app.inj (Tm.pi.inj (Tm.pi.inj r).2).2).2).1
    rw [e,up,up,sub_ren_succ,sub_ren_succ,sub_ren]
    have z : (fun k => suffix σ (ρ i) (Nat.succ k)) = suffix σ (ρ i + 1) := by
      funext k
      unfold suffix
      rw [show ρ i + k.succ = ρ i + 1 + k by omega]
    rw [z]
  rw [e] at l
  exact ⟨a,b,y,n,l⟩

def iter (F : Tm S) : Nat → Tm S
  | 0 => var 0
  | n+1 => app F (iter F n)

def cut (F : Tm S) (n : Nat) := fun j => iter F (n-j)

theorem finite (F : Tm S) (n : Nat) : Until F n (cut F n) := by
  intro i l
  unfold cut
  rw [show n-i = n-(i+1)+1 by omega,iter]
  exact .nil

theorem plug (c : Independent F) (n : Nat) :
    (iter F n).sub (fun i => app F (var i)) = iter F (n+1) := by
  induction n with
  | zero => rfl
  | succ n h => rw [iter,sub,c _,h,← iter.eq_2]

theorem massStep (F : Tm S) (n : Nat) : mass (iter F n) < mass (iter F (n+1)) := by
  rw [iter,mass]
  omega

/-- A one-hole observer can read its input back syntactically, even
    if all the other variables happen to receive the same values. -/
def Observes (m : Tm S) :=
  ∀ {σ τ}, m.sub σ = m.sub τ → σ 0 = τ 0

private theorem dc (h : D P [] m t) : Independent m :=
  fun τ => (NormalTelescope.scope h τ var (by intro i k; cases k)).trans (sub_id _)

private theorem insert (d : D P [] m t) (v : Valid P .ordinary Γ) : D P Γ m t := by
  have u := transport d (σ := var) (Δ := Γ) ⟨v,fun l => by cases l⟩
  rwa [sub_id,sub_id] at u

private theorem iterateType {p : S} (w : D P [] A (sort p))
    (d : D P [] F (pi A (A.ren Nat.succ))) (n : Nat) :
    D P [A] (iter F n) A := by
  induction n with
  | zero =>
    have k := Has.start w
    rw [ren_as_sub,dc w _] at k
    exact k
  | succ n h =>
    have k := Has.app (insert d (valid h)) h
    rwa [inst_ren_succ] at k

theorem cutType {p : S} (w : D P [] A (sort p))
    (d : D P [] F (pi A (A.ren Nat.succ))) (l : D P [A] m t) (n : Nat) :
    D P [A] (m.sub (cut F n)) (t.sub (cut F n)) := by
  apply transport l
  refine ⟨valid l,?_⟩
  intro i U k
  cases k with
  | zero =>
    rw [sub_ren,dc w _]
    exact iterateType w d _
  | succ g => cases g

/-- The only varying input is the single bound position in m.
    No termination condition is imposed on F or on m. -/
theorem impossible {p : S} (w : D P [] A (sort p))
    (d : D P [] F (pi A (A.ren Nat.succ))) (l : D P [A] m t)
    (a : Observes m) (g : Stream F σ) (b : Bare σ)
    (j : Separate (fun i => suffix σ (ρ i))) : ¬ Returns σ ρ m s := by
  intro bad
  obtain ⟨U,Z,Y,n,k⟩ := symbolic (dc d) g b j bad
  let u := fun i => app F (var i)
  have e : (m.sub (cut F n)).sub u = m.sub (cut F (n+1)) := by
    rw [sub_sub]
    apply NormalTelescope.scope l
    intro i hi
    have : i = 0 := by simp at hi; exact hi
    subst i
    exact plug (dc d) n
  have diff : (m.sub (cut F n)).sub u ≠ m.sub (cut F n) := by
    rw [e]
    intro eq
    have r : iter F (n+1) = iter F n := a eq
    exact (Nat.ne_of_lt (massStep F n)) (congrArg mass r.symm)
  have y : (up (m.ren Nat.succ)).sub (lift (lift (cut F (n+1)))) =
      up (m.sub (cut F n)) := by
    rw [up,up,sub_ren_succ,sub_ren_succ,sub_ren]
    have r : (fun j => cut F (n+1) j.succ) = cut F n := by
      funext j
      unfold cut
      rw [Nat.succ_sub_succ_eq_sub]
    rw [r]
  have z := k (cut F (n+1)) (fun i r => finite F _ i (by omega))
  have q : (frame s U Z (up (m.ren Nat.succ)) Y).sub (cut F (n+1)) =
      frame s (U.sub (cut F (n+1))) (Z.sub (lift (cut F (n+1))))
        (up (m.sub (cut F n))) (Y.sub (lift (lift (lift (cut F (n+1)))))) := by
    rw [← y]
    rfl
  rw [q] at z
  have h := Subject.reduction (cutType w d l _ ) z.red
  rw [← e] at z
  exact noOpenStep (fun i => .inr ⟨F,rfl⟩) diff z h

end FrontierResearch.Packet
