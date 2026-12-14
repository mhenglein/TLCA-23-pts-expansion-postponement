import CofinalSortTest
import FrontierResearch.Erasing

/-!
Standardization for the normalizing part of the criterion. The proof
extends the simulation in FrontierResearch.WeakHead to both components
of binders. The whole term and all annotations are retained.
-/
namespace FrontierResearch.CofinalSort
open Tm Regular WeakHead
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {m n f a b g v w A B X Y : Tm S}

private theorem mapStep (s : Step m n) (σ : Nat → Tm S) :
    Step (m.sub σ) (n.sub σ) := by
  induction s with
  | root => rw [sub_inst]; exact .root
  | left _ i => exact .left i

/-- A head path may precede descent into each constructor. -/
private inductive Std : Tm S → Tm S → Prop
  | var {i : Nat} : Std (var i) (var i)
  | sort {q : S} : Std (sort q) (sort q)
  | prod {A B X Y : Tm S} : Std A X → Std B Y → Std (pi A B) (pi X Y)
  | fn {A B X Y : Tm S} : Std A X → Std B Y → Std (lam A B) (lam X Y)
  | arg {f a g b : Tm S} : Std f g → Std a b → Std (app f a) (app g b)
  | head {x y z : Tm S} : Step x y → Std y z → Std x z

private theorem Std.red (t : Std m n) : Red m n := by
  induction t with
  | var | sort => exact .refl
  | prod _ _ i j => exact .pi i j
  | fn _ _ i j => exact .lam i j
  | arg _ _ i j => exact .app i j
  | head s _ i => exact s.red.trans i

private theorem Std.id (m : Tm S) : Std m m := by
  induction m with
  | var => exact .var
  | sort => exact .sort
  | pi _ _ i j => exact .prod i j
  | lam _ _ i j => exact .fn i j
  | app _ _ i j => exact .arg i j

private theorem Std.rename (h : Std m n) (ρ : Nat → Nat) :
    Std (m.ren ρ) (n.ren ρ) := by
  induction h generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | prod _ _ i j => exact .prod (i _) (j _)
  | fn _ _ i j => exact .fn (i _) (j _)
  | arg _ _ i j => exact .arg (i _) (j _)
  | head s _ i =>
    refine .head ?_ (i ρ)
    rw [ren_as_sub, ren_as_sub]
    exact mapStep s _

private theorem Std.sub (h : Std m n) {σ τ : Nat → Tm S}
    (d : ∀ i, Std (σ i) (τ i)) : Std (m.sub σ) (n.sub τ) := by
  have up {σ τ : Nat → Tm S} (e : ∀ i, Std (σ i) (τ i)) :
      ∀ i, Std (lift σ i) (lift τ i) := by
    rintro (_ | i)
    · exact .var
    · exact (e i).rename _
  induction h generalizing σ τ with
  | var => exact d _
  | sort => exact .sort
  | prod _ _ i j => exact .prod (i d) (j (up d))
  | fn _ _ i j => exact .fn (i d) (j (up d))
  | arg _ _ i j => exact .arg (i d) (j d)
  | head s _ i => exact .head (mapStep s σ) (i d)

private theorem Std.call (h : Std f (lam A b)) (k : Std a v) :
    Std (app f a) (b.inst v) := by
  generalize e : lam A b = u at h
  induction h with
  | @fn L B X Y _ d =>
    cases e
    refine .head (.root (A := L)) (d.sub (σ := single a) (τ := single v) ?_)
    rintro (_ | i)
    · exact k
    · exact .var
  | head t _ i => exact .head (.left t) (i e)
  | _ => cases e

private theorem Std.after (h : Std m n) (p : Par n w) : Std m w := by
  induction h generalizing w with
  | var => cases p; exact .var
  | sort => cases p; exact .sort
  | prod _ _ i j => cases p with | pi r t => exact .prod (i r) (j t)
  | fn _ _ i j => cases p with | lam r t => exact .fn (i r) (j t)
  | arg _ _ i j =>
    cases p with
    | app r s => exact .arg (i r) (j s)
    | beta r s => exact (i (.lam (.id _) r)).call (j s)
  | head t _ i => exact .head t (i p)

def NoFunction (f : Tm S) := ∀ ⦃A b⦄, ¬ Red f (lam A b)

theorem noFunction (d : Red f g) (x : NF g) (y : NonLam g) : NoFunction f := by
  intro A b s
  obtain ⟨_, l, k⟩ := ((Conv.red d).symm.trans (.red s)).join
  cases x.frozen l
  obtain ⟨_, _, e, _⟩ := Root.fromLam k
  exact y e

/-- Take a weak-head step first. Under a binder take its annotation
    first. Inspect arguments only after a normal non-lambda function.
    The extra function-position clause applies to a rigid head. -/
inductive First : Tm S → Tm S → Prop
  | head {m n : Tm S} : Step m n → First m n
  | funPos {m n a : Tm S} : NoFunction m → First m n → First (app m a) (app n a)
  | arg {f a b : Tm S} : NF f → NonLam f → First a b → First (app f a) (app f b)
  | ann {A X b : Tm S} : First A X → First (lam A b) (lam X b)
  | body {A b c : Tm S} : NF A → First b c → First (lam A b) (lam A c)
  | dom {A X B : Tm S} : First A X → First (pi A B) (pi X B)
  | cod {A B C : Tm S} : NF A → First B C → First (pi A B) (pi A C)

theorem First.one (h : First m n) : Erasing.One m n := by
  induction h with
  | head t =>
    induction t with
    | root => exact .beta
    | left _ i => exact .funPos i
  | funPos _ _ i => exact .funPos i
  | arg _ _ _ i => exact .arg i
  | ann _ i => exact .ann i
  | body _ _ i => exact .body i
  | dom _ i => exact .dom i
  | cod _ _ i => exact .cod i

theorem First.project (h : First m n) (r : Red m v) :
    Red n v ∨ ∃ w, First v w ∧ Red n w := by
  induction h generalizing v with
  | head t =>
    rcases WeakHead.project t r with l | ⟨_, x, y⟩
    · exact .inl l
    · exact .inr ⟨_, .head x, y⟩
  | funPos no _ i =>
    obtain ⟨_, _, l, k, rfl | ⟨_, _, rfl, _⟩⟩ := Root.fromApp r
    · rcases i l with u | ⟨_, t, d⟩
      · exact .inl (.app u k)
      · exact .inr ⟨_, .funPos (fun _ _ z => no (l.trans z)) t, .app d k⟩
    · exact (no l).elim
  | arg x y _ i =>
    obtain ⟨_, _, l, k, rfl | ⟨_, _, rfl, _⟩⟩ := Root.fromApp r
    · cases x.frozen l
      rcases i k with u | ⟨_, t, d⟩
      · exact .inl (.app .refl u)
      · exact .inr ⟨_, .arg x y t, .app .refl d⟩
    · exact (y (x.frozen l).symm).elim
  | ann _ i =>
    obtain ⟨_, _, rfl, l, k⟩ := Root.fromLam r
    rcases i l with u | ⟨_, t, d⟩
    · exact .inl (.lam u k)
    · exact .inr ⟨_, .ann t, .lam d k⟩
  | body z _ i =>
    obtain ⟨_, _, rfl, l, k⟩ := Root.fromLam r
    cases z.frozen l
    rcases i k with u | ⟨_, t, d⟩
    · exact .inl (.lam .refl u)
    · exact .inr ⟨_, .body z t, .lam .refl d⟩
  | dom _ i =>
    obtain ⟨_, _, rfl, l, k⟩ := r.pi_inv
    rcases i l with u | ⟨_, t, d⟩
    · exact .inl (.pi u k)
    · exact .inr ⟨_, .dom t, .pi d k⟩
  | cod z _ i =>
    obtain ⟨_, _, rfl, l, k⟩ := r.pi_inv
    cases z.frozen l
    rcases i k with u | ⟨_, t, d⟩
    · exact .inl (.pi .refl u)
    · exact .inr ⟨_, .cod z t, .pi .refl d⟩

inductive Firsts : Tm S → Tm S → Prop
  | refl {m : Tm S} : Firsts m m
  | next {m n v : Tm S} : First m n → Firsts n v → Firsts m v

theorem Firsts.red (h : Firsts m n) : Red m n := by
  induction h with
  | refl => exact .refl
  | next s _ i => exact s.one.red.trans i

theorem Firsts.trans (h : Firsts m n) (k : Firsts n v) : Firsts m v := by
  induction h with
  | refl => exact k
  | next s _ i => exact .next s (i k)

private theorem liftPath (h : Firsts m n) (F : Tm S → Tm S)
    (k : ∀ ⦃x y⦄, Red m x → First x y → First (F x) (F y)) : Firsts (F m) (F n) := by
  induction h with
  | refl => exact .refl
  | next s _ i => exact .next (k .refl s) (i fun _ _ r => k (s.one.red.trans r))

/-- Normalization includes binder annotations and both product fields. -/
theorem order (r : Red m n) (h : NF n) : Firsts m n := by
  have d := r.preserve (Q := Std m) (fun x y => x.after y) (.id _)
  clear r
  induction d with
  | var | sort => exact .refl
  | head t _ i => exact .next (.head t) (i h)
  | @prod A B X Y _ _ i j =>
    cases h with
    | pi u v =>
      exact (liftPath (i u) (fun Z => pi Z B) (fun _ _ _ => First.dom)).trans
        (liftPath (j v) (pi X) (fun _ _ _ => First.cod u))
  | @fn A B X Y _ _ i j =>
    cases h with
    | lam u v =>
      exact (liftPath (i u) (fun Z => lam Z B) (fun _ _ _ => First.ann)).trans
        (liftPath (j v) (lam X) (fun _ _ _ => First.body u))
  | @arg f a g b e _ i j =>
    cases h with
    | app u v z =>
      have rigid := noFunction e.red u z
      exact (liftPath (i u) (fun x => app x a)
        (fun _ _ s => First.funPos (fun _ _ l => rigid (s.trans l)))).trans
        (liftPath (j v) (app g) (fun _ _ _ => First.arg u z))

/-- A last successful term can be located even if each intermediate
    attempt is allowed an arbitrarily long detour. -/
theorem boundary {G : Tm S → Prop} (d : Firsts m n) (nf : NF n)
    (init : G m) (bad : ¬ G n) :
    ∃ x y, Red m x ∧ G x ∧ First x y ∧ Red y n ∧ ∀ ⦃z⦄, Red y z → ¬ G z := by
  suffices ∀ ⦃v⦄, Red m v → G v →
      ∃ x y, Red v x ∧ G x ∧ First x y ∧ Red y n ∧ ∀ ⦃z⦄, Red y z → ¬ G z
      from this .refl init
  clear init
  induction d with
  | refl =>
    intro v r t
    cases nf.frozen r
    exact (bad t).elim
  | next h d ih =>
    intro v r t
    rcases h.project r with k | ⟨w, j, k⟩
    · exact ih nf bad k t
    by_cases u : ∃ z, Red w z ∧ G z
    · obtain ⟨_, l, s⟩ := u
      obtain ⟨_, _, f, a, b, c⟩ := ih nf bad (k.trans l) s
      exact ⟨_, _, j.one.red.trans (l.trans f), a, b, c⟩
    · exact ⟨_, _, .refl, t, j, nf.down ((Conv.red k).symm.trans (.red d.red)),
        fun _ p q => u ⟨_, p, q⟩⟩

open BareResult
open FailedReturn (NoNormal)
variable {P : Spec S} {Γ : List (Tm S)} {N : Tm S}

/-- One contraction in a weakly normalizing body. -/
def NormalLoss (P : Spec S) :=
  ∃ Γ N B C Z p, Bare N ∧ R P Γ (arrow N B) (sort p) ∧
    First B C ∧ Red C Z ∧ NF Z ∧ Lost P Γ (arrow N C)

/-- A single complete development, with no normal form on either side. -/
def InfiniteLoss (P : Spec S) :=
  ∃ Γ N B p, Bare N ∧ R P Γ (arrow N B) (sort p) ∧
    NoNormal B ∧ Lost P Γ (arrow N (dev B))

theorem split (P : Spec S) : ¬ EP P ↔ InfiniteLoss P ∨ NormalLoss P := by
  constructor
  · intro fail
    obtain ⟨Γ, N, B, p, z, w, g⟩ := (failure P).mp fail
    by_cases t : ∃ Z, Red B Z ∧ NF Z
    · obtain ⟨Z, r, nf⟩ := t
      have miss : ¬ Sorted P Γ N Z := by
        intro v
        have d := nf.down ((Conv.red (Par.id B).triangle.red).symm.trans (.red r))
        exact (lostIff z).mp g ⟨_, d, v⟩
      obtain ⟨_, _, _, ⟨_, e⟩, j, k, l⟩ := boundary (G := Sorted P Γ N)
        (order r nf) nf ⟨_, w⟩ miss
      exact .inr ⟨_, _, _, _, _, _, z, e, j, k, nf,
        (lostIff z).mpr (by rintro ⟨_, h, a⟩; exact l h a)⟩
    · exact .inl ⟨_, _, _, _, z, w, fun _ r nf => t ⟨_, r, nf⟩, g⟩
  · rintro (⟨_, _, _, _, _, w, _, g⟩ | ⟨_, _, _, _, _, _, _, w, j, _, _, g⟩)
    · exact g.exclude w (.pi .refl ((Par.id _).triangle.red.ren _))
    · exact g.exclude w (.pi .refl (j.one.red.ren _))

theorem infiniteGone (g : InfiniteLoss P) (lo : Nat) : LambdaInput.Gone P lo := by
  obtain ⟨_, _, B, _, _, w, nn, h⟩ := g
  have k := (Par.id B).triangle.red
  exact gone w (.pi .refl (k.ren _)) h
    (arrowDivergent (fun _ r => nn (k.trans r)) _) lo

theorem remaining (P : Spec S) (lo : Nat) :
    ¬ EP P ↔ LambdaInput.Gone P lo ∨ NormalLoss P := by
  constructor
  · intro bad
    exact ((split P).mp bad).imp_left (fun g => infiniteGone g lo)
  · rintro (a | b)
    · exact LambdaInput.enough (.inr (.inl a))
    · exact (split P).mpr (.inr b)

/-- In the normalizing case the failing body itself can be arranged
    to have an R sort, followed by a single contraction losing all types.
    No additional outer product test occurs in this statement. -/
def Single (P : Spec S) :=
  ∃ Γ B C Z p, R P Γ B (sort p) ∧ First B C ∧ Red C Z ∧ NF Z ∧ Lost P Γ C

theorem NormalLoss.single (u : NormalLoss P) : Single P := by
  obtain ⟨Γ, N, B, C, Z, p, _, h, j, k, nf, bad⟩ := u
  obtain ⟨_, q, x, y, rule⟩ := Pair.form h
  have b : R P Γ B (sort q) := by
    have t := Thin.drop (m := B) (valid x) y .refl
    rwa [Thin.lower] at t
  have d := j.one.red.trans k
  have impossible : ¬ ∃ T, R P Γ Z T := by
    rintro ⟨_, z⟩
    have s := Subject.reduction (Subject.sound b) d
    obtain ⟨_, e⟩ := ProductHead.someSort z s
    exact bad (.pi .refl (k.ren _)) _ (.prod x (.wk (nf.retype e s) x) rule)
  obtain ⟨_, _, r, ⟨_, w⟩, a, v, l⟩ := boundary (G := fun t => ∃ T, R P Γ t T)
    (order d nf) nf ⟨_, b⟩ impossible
  obtain ⟨_, f⟩ := ProductHead.someSort w (Subject.reduction (Subject.sound b) r)
  exact ⟨_, _, _, _, _, f, a, v, nf, fun _ i _ t => l i ⟨_, t⟩⟩

theorem sharp (P : Spec S) (lo : Nat) :
    ¬ EP P ↔ LambdaInput.Gone P lo ∨ Single P := by
  refine ⟨fun b => ((remaining P lo).mp b).imp_right NormalLoss.single, ?_⟩
  rintro (a | ⟨_, _, _, _, _, w, t, _, _, g⟩)
  · exact LambdaInput.enough (.inr (.inl a))
  · exact g.exclude w t.one.red

end FrontierResearch.CofinalSort
