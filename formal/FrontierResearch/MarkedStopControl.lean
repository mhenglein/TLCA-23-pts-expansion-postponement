import FrontierResearch.MarkedStopSubst

namespace FrontierResearch.MarkedStop.Control
open Tm Regular ContextStep BareResult
open Delay (P star)
open Erasing (One)

-- The expansion proposed in Q041. The argument I is an abstraction.
def C := pi star star
def H := pi C star
def I := lam star (var 0)
def N := family C 0
def call (i : Nat) (a : Tm Unit) := app (lam C (app (var (i+1)) (var 0))) a
def W := pi C (call 1 (var 0))
def b : Tm Unit := lam star (app (var 1) I)
def T := pi star (call 2 I)

private theorem cs {Γ} (v : Valid P .only Γ) : R P Γ C star := by
  have s : R P Γ star star := v.sorts trivial
  exact .prod s (.wk s s) trivial

private theorem form {Γ i a} (h : R P Γ (var i) H) (d : R P Γ a C) :
    R P Γ (call i a) star := by
  have c := cs (valid d)
  have s : R P Γ star star := (valid d).sorts trivial
  have f : R P (C :: Γ) (app (var (i+1)) (var 0)) star :=
    .app (B := star) (.wk h c) (.start c)
  exact .app (B := star) (.abs f (.prod (u := ()) c (.wk s c) trivial)) d

theorem declarations : R P [H] W star ∧ R P [H] N star ∧ One W N := by
  have s : R P [] star star := .ax trivial
  have c := cs (valid s)
  have h : R P [] H star := .prod c (.wk s c) trivial
  have k := cs (valid (Has.start h))
  have l : R P [C,H] (var 1) H := .wk (.start h) k
  have z : R P [C,H] (var 0) C := .start k
  exact ⟨.prod k (form l z) trivial, .prod k (.app (B := star) l z) trivial,
    .cod (.beta (b := app (var 2) (var 0)))⟩

theorem old : R P [W,H] b T := by
  have w := declarations.1
  have s : R P [W,H] star star := ((valid w).extend w).sorts trivial
  have d := Has.wk s s
  have y : R P [star,W,H] I C := .abs (.start d) (cs (valid d))
  have h : R P [star,W,H] (var 2) H :=
    (valid d).vars (.succ (.succ .zero))
  exact .abs (.app (B := call 3 (var 0)) (.wk (.start w) s) y)
    (.prod (u := ()) s (form h y) trivial)

private theorem allowed : End P C :=
  .reforms (Uniqueness.functionalReforms Reflection.oneSort.1) (.prod .sort .sort)

/-- Weakening below x supplies a second variable with the reduced
    declaration. Both routes give the same unchanged abstraction. -/
theorem exampleQ041 :
    DeferredSort.ProductsOnly P [H] W ∧
    (∃ U, Red T U ∧ R P [N,H] b U) ∧ ¬ R P [N,H] b T := by
  obtain ⟨_,n,r⟩ := declarations
  refine ⟨products (.prod .sort .sort) (i := 0) r.red,
    substitute (i := 1) allowed (r.red.ren Nat.succ) (.red (r.red.ren Nat.succ))
      (below old n) (.start n), ?_⟩
  intro v
  obtain ⟨_,_,p,w,_⟩ := Repair.generation v
  obtain ⟨_,_,eq,_,u⟩ := p.pi_inv
  change pi star (call 2 I) = _ at eq
  cases eq
  obtain ⟨_,_,g,_,f⟩ := Pair.appInv w
  have k := Pair.varInv g (.succ .zero)
  have q := (bare (.prod .sort .sort : Bare C) 2).fixed k
  change pi _ _ = pi C (mark 2) at q
  cases q
  obtain ⟨_,eq,_⟩ := ContextForce.spine (i := 2) (a := I) (f.trans u)
  cases eq

theorem moved : ∃ U, Red T U ∧ R P [N,H] b U :=
  move (i := 0) allowed declarations.2.2.red (.red declarations.2.2.red) old declarations.2.1

theorem omegaDomain : End Universal.Ω (pi Erasing.e Erasing.e) :=
  .pi .sort .fresh

-- A contraction between the inserted lambda and a generic argument.
def cross := app (lam star (app (var 2) (var 1))) (app (var 0) star)
def crossOut := app (lam star (app (var 1) I)) star

theorem boundary : One (cross.inst I) crossOut ∧
    ∃ a G : Tm Unit, Red I a ∧ Red G (mark 0) ∧ crossOut = G.inst a := by
  have p : One (cross.inst I) crossOut := .arg (.beta (b := var 0))
  exact ⟨p,project (Z := cross) (.beta (b := app (var 2) (var 1))) p.red⟩

-- Two copies of a single argument can reduce differently.
def D₀ := app (lam star star) star
def double := app (lam star (app (var 2) (var 1))) (var 0)
def mixed := app (lam star (app (var 1) D₀)) star

private theorem alternatives {G} (r : Red double G) : G = double ∨ G = mark 0 := by
  obtain ⟨_,_,f,y,t⟩ := Root.fromApp r
  obtain ⟨_,_,rfl,d,b⟩ := Root.fromLam f
  cases d.fromSort
  cases (Bare.app .var .var).fixed b
  cases Bare.var.fixed y
  rcases t with rfl | ⟨_,_,z,k⟩
  · exact .inl rfl
  cases z
  exact .inr ((Bare.app .var .var : Bare (mark 0)).fixed k)

/-- The recovered generic expression need not be a reduct of the
    original one. Failure persists even at an R-sorted endpoint. -/
theorem notUniform :
    One (double.inst D₀) mixed ∧ R P [C] mixed star ∧
    (∃ a G : Tm Unit, Red D₀ a ∧ Red G (mark 0) ∧ mixed = G.inst a) ∧
    ¬ ∃ a G : Tm Unit, Red D₀ a ∧ Red double G ∧ mixed = G.inst a := by
  have p : One (double.inst D₀) mixed := .arg (.beta (b := star))
  have s : R P [] star star := .ax trivial
  have c := cs (valid s)
  have z := Has.wk s c
  have y : R P [C] D₀ star :=
    .app (B := star) (.abs (.wk z z) (.prod (u := ()) z (.wk z z) trivial)) z
  have h : R P [C] (app (var 0) D₀) star := .app (B := star) (.start c) y
  have w : R P [C] mixed star :=
    .app (B := star) (.abs (.wk h z) (.prod (u := ()) z (.wk z z) trivial)) z
  refine ⟨p,w,project (Z := double) (.beta (b := app (var 2) (var 1))) p.red,?_⟩
  rintro ⟨a,G,_,r,t⟩
  rcases alternatives r with rfl | rfl
  · have u : star = a := (Tm.app.inj t).2
    cases u
    cases t
  · cases t

def other := app (lam star (app (var 1) star)) D₀

private theorem copiesReduce {a b c d : Tm Unit}
    (r : Red (app (lam star (app (var 1) a)) b)
      (app (lam star (app (var 1) c)) d)) : Red a c ∧ Red b d := by
  obtain ⟨_,_,p,q,t⟩ := Root.fromApp r
  obtain ⟨_,_,rfl,_,g⟩ := Root.fromLam p
  obtain ⟨_,rfl,u⟩ := ContextForce.spine g
  rcases t with z | ⟨_,_,z,v⟩
  · cases z; exact ⟨u,q⟩
  cases z
  obtain ⟨_,bad,_⟩ := ContextForce.spine (i := 0) v
  cases bad

theorem incomparable :
    One (double.inst D₀) other ∧ ¬ Red mixed other ∧ ¬ Red other mixed ∧
    ∃ a G : Tm Unit, Red D₀ a ∧ Red G (mark 0) ∧ other = G.inst a := by
  have p : One (double.inst D₀) other :=
    .funPos (.body (.arg (.beta (b := star))))
  exact ⟨p,fun q => (by cases (copiesReduce q).2.fromSort),
    fun q => (by cases (copiesReduce q).1.fromSort),
    project (Z := double) (.beta (b := app (var 2) (var 1))) p.red⟩

end FrontierResearch.MarkedStop.Control
