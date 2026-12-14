import PacketTypes
import PacketVisits

/-! Check both natural choices of evaluation order in the proposed
    recursive construction and a bounded positive example. -/
namespace FrontierResearch.Packet.Control
open Tm Regular Family HeadFrame
open Delay (P)
open Loop (arr s)
open ContextStep (sh)
open TwinStream (Head)
open Saturation (AtHead)
open Uniqueness (view)
variable {A B δ F c h x y a m t T : Term} {Γ : List Term} {σ : Nat → Term}

def cast (X D : Term) := arr X (arr s D)
def consumer (S : Term) := pi s (pi s (arr (cast (var 1) (var 0)) (up S)))
def packet := pi s (arr (consumer (var 0)) (var 0))
def trio (f X D c : Term) := app (app (app f X) D) c
def pack := lam s (lam s (lam (cast (var 1) (var 0))
  (lam s (lam (consumer (var 0)) (trio (var 0) (var 4) (var 3) (var 2))))))

def piece (X D c : Term) :=
  pi (arr (arr X D) s) (app (var 0)
    (lam (sh X) (app (app (up c) (var 0)) s)))
def G := piece (var 2) (var 1) (var 0)
def receive (b : Term) := lam s (lam s (lam (cast (var 1) (var 0)) b))
def take (p S b : Term) := app (app p S) (receive b)
def U (p : Term) := take p s (arr s G)
def V (p : Term) := take p s G
def ident (A : Term) := lam A (var 0)
def later := trio pack (U (var 0)) (V (var 0)) (ident (U (var 0)))
def lazyOp := lam packet later
def now := trio pack (arr s G) G (ident (arr s G))
def strict := lam packet (take (var 0) packet now)

private theorem empty : Valid P .only [] := ⟨fun h => .ax h,fun h => by cases h⟩

theorem packetR : R P [] packet s :=
  Certify.sound (k := 22) empty rfl

theorem upper : R P [packet] (U (var 0)) s :=
  Certify.sound (k := 32) (empty.extend packetR) rfl

theorem lower : R P [packet] (V (var 0)) s :=
  Certify.sound (k := 32) (empty.extend packetR) rfl

theorem observes : Observes (U (var 0)) :=
  fun h => (Tm.app.inj (Tm.app.inj h).1).1

theorem requested : R P [packet] (app (app pack (U (var 0))) (V (var 0)))
    (arr (cast (U (var 0)) (V (var 0))) packet) :=
  Certify.sound (k := 45) (empty.extend packetR) rfl

theorem strictR : R P [] strict (arr packet packet) :=
  Certify.sound (k := 52) empty rfl

/-- The two observations of an unknown packet cannot be compared
    by assuming that the packet is a constructor. -/
theorem clash : ¬ Conv (U (var 0)) (arr s (V (var 0))) := by
  intro u
  obtain ⟨_,q,w⟩ := u.join
  obtain ⟨_,_,rfl,_,_⟩ := w.pi_inv
  have t : AtHead 0 (U (var 0)) := .app (.app .var)
  cases t.red q

theorem lazyFails (t : Term) : ¬ D P [] lazyOp t := by
  intro q
  cases view q with
  | abs z _ _ =>
    cases view z with
    | app g h _ =>
      have v : R P [packet] (ident (U (var 0))) (arr (U (var 0)) (U (var 0))) :=
        .abs (.start upper) (.prod (u := ()) upper (.wk upper upper) trivial)
      have left := Uniqueness.unique Reflection.oneSort.1 (Subject.sound v) h
      have right := Uniqueness.unique Reflection.oneSort.1 g (Subject.sound requested)
      have e := (Uniqueness.piParts (left.trans (Uniqueness.piParts right).1)).2
      have a := convSub e (single s)
      rw [← inst,inst_ren_succ,← inst,inst_ren_succ] at a
      exact clash a

def Tracks (m : Term) := ∃ y, Red m y ∧ AtHead 0 y

private theorem stop (h : Tracks m) (d : Ready m) : False := by
  obtain ⟨_,l,k⟩ := h
  obtain ⟨_,_,p⟩ := d
  obtain ⟨_,u,v⟩ := ((Conv.red l).symm.trans (.red p.red)).join
  obtain ⟨_,_,rfl,_,_⟩ := v.pi_inv
  cases k.red u

theorem iterTracks (v : Independent F) (h : Tracks (app F (var 0))) (n : Nat) :
    Tracks (iter F n) := by
  induction n with
  | zero => exact ⟨_,.refl,.var⟩
  | succ n ih =>
    obtain ⟨x,p,q⟩ := ih
    obtain ⟨y,r,l⟩ := h
    have e := r.sub (single x)
    rw [sub,v _] at e
    exact ⟨_,(Red.app .refl p).trans e,l.sub (σ := single x) q⟩

private theorem tracksSub (p : Tracks m) (k : Tracks (σ 0)) : Tracks (m.sub σ) := by
  obtain ⟨_,q,h⟩ := p
  have u {t : Term} (l : AtHead 0 t) : Tracks (t.sub σ) := by
    induction l with
    | var => exact k
    | app _ ih =>
      obtain ⟨_,a,b⟩ := ih
      exact ⟨_,.app a .refl,.app b⟩
  obtain ⟨_,a,b⟩ := u h
  exact ⟨_,(q.sub σ).trans a,b⟩

/-- A producer that must first open the next input cannot deliver
    a product to a consumer that must open its argument too. -/
theorem strictBlocks (v : Independent F) (g : Stream F σ)
    (h : Tracks (app F (var 0))) (p : Tracks m) :
    ¬ Ready (m.sub σ) := by
  rintro ⟨_,_,k⟩
  obtain ⟨_,_,n,u⟩ := reify v g k
  exact stop (tracksSub p (σ := cut F n) (iterTracks v h n)) ⟨_,_,u _ (finite F n)⟩

theorem strictResult (i : Nat) :
    R P [] (U (run packet strict i)) s ∧
      ∀ X Y, ¬ Red (U (run packet strict i)) (pi X Y) := by
  refine ⟨instantiate upper (typed packetR strictR i),?_⟩
  intro X Y p
  have g : Tracks (app strict (var 0)) := ⟨_,.beta,.app (.app .var)⟩
  exact strictBlocks (NormalTelescope.closed strictR) ((runStream packet strict).suffixes i)
    g (m := U (var 0)) ⟨_,.refl,.app (.app .var)⟩ (readyOf (WeakHead.standard p))

theorem excluded (v : D P [] F (arr packet packet)) :
    ∃ n, ∀ i, n ≤ i → ¬ attempts (argument packet) F (U (var 0)) i :=
  finiteMatches (fun _ => rfl) (Subject.sound packetR) v (Subject.sound upper) observes

/-- A single step on a named input really does work. -/
def X₀ := arr s s
def base := trio pack X₀ s (ident X₀)

theorem concrete : R P [] base packet ∧
    R P [] (trio pack (U base) (V base) (ident (U base))) packet ∧
    Head (U base) (frame () s (arr (arr X₀ s) s) (up X₀) (sh (up X₀))) ∧
    R P [] (piece X₀ s (ident X₀)) s := by
  refine ⟨Certify.sound (k := 40) empty rfl,Certify.sound (k := 75) empty rfl,
    ?_,Certify.sound (k := 30) empty rfl⟩
  exact .cons (.left (.left (.left (.left .root))))
    (.cons (.left (.left (.left .root)))
      (.cons (.left (.left .root))
        (.cons (.left .root)
          (.cons .root (.cons (.left (.left .root))
            (.cons (.left .root) (.cons .root .nil)))))))

open WeakHead (Step)

/-- Replace the sort by an inert product in raw syntax. This lets
    product standardization also detect a reduct to the sort. -/
private def mark : Term → Term
  | var j => var j
  | sort _ => pi s s
  | lam A b => lam (mark A) (mark b)
  | pi A B => pi (mark A) (mark B)
  | app f a => app (mark f) (mark a)

private theorem markRen (m : Term) (ρ : Nat → Nat) :
    mark (m.ren ρ) = (mark m).ren ρ := by
  induction m generalizing ρ with
  | var | sort => rfl
  | app _ _ i j | lam _ _ i j | pi _ _ i j => rw [ren,mark,mark,ren,i,j]

private theorem markSub (m : Term) (σ : Nat → Term) :
    mark (m.sub σ) = (mark m).sub (fun j => mark (σ j)) := by
  have e (σ : Nat → Term) : (fun j => mark (lift σ j)) = lift (fun j => mark (σ j)) := by
    funext j
    cases j with
    | zero => rfl
    | succ j => exact markRen _ _
  induction m generalizing σ with
  | var | sort => rfl
  | app _ _ i j => rw [sub,mark,mark,sub,i,j]
  | lam _ _ i j | pi _ _ i j => rw [sub,mark,mark,sub,i,j,e]

private theorem markInst (m a : Term) :
    mark (m.inst a) = (mark m).inst (mark a) := by
  rw [inst,inst,markSub]
  have e : (fun j => mark (single a j)) = single (mark a) := by
    funext j
    cases j <;> rfl
  rw [e]

private theorem markRed (r : Red x y) : Red (mark x) (mark y) := by
  induction r with
  | refl => exact .refl
  | trans _ _ a b => exact a.trans b
  | beta => rw [markInst]; exact .beta
  | app _ _ a b => exact .app a b
  | lam _ _ a b => exact .lam a b
  | pi _ _ a b => exact .pi a b

private theorem markStep (r : Step x y) : Step (mark x) (mark y) := by
  induction r with
  | root => rw [markInst]; exact .root
  | left _ h => exact .left h

private theorem markStream (g : Stream F σ) : Stream (mark F) (fun i => mark (σ i)) := by
  have p {x y : Term} (r : Head x y) : Head (mark x) (mark y) := by
    induction r with
    | nil => exact .nil
    | cons r _ j => exact .cons (markStep r) j
  intro i
  obtain ⟨_,a,b⟩ := g i
  exact ⟨_,markStep a,p b⟩

private theorem markTracks (h : Tracks m) : Tracks (mark m) := by
  obtain ⟨_,r,k⟩ := h
  refine ⟨_,markRed r,?_⟩
  clear r
  induction k with
  | var => exact .var
  | app _ ih => exact .app ih

private theorem markInd (v : Independent F) : Independent (mark F) := by
  intro τ
  have t := markSub F (fun _ => s)
  rw [v _] at t
  calc
    _ = ((mark F).sub (fun _ => mark s)).sub τ := congrArg (fun x : Term => x.sub τ) t
    _ = (mark F).sub (fun _ => mark s) := by rw [sub_sub]; rfl
    _ = _ := t.symm

theorem strictNoSort (v : Independent F) (g : Stream F σ)
    (h : Tracks (app F (var 0))) (p : Tracks m) : ¬ Red (m.sub σ) s := by
  intro l
  have z := markRed l
  rw [markSub] at z
  exact strictBlocks (markInd v) (markStream g) (markTracks h) (markTracks p)
    (readyOf (WeakHead.standard (A := s) (B := s) z))


private theorem headFun (d : D P [] m (pi A B)) (h : ∀ t, ¬ Step m t) :
    ∃ X y, m = lam X y := by
  have apart {u v : Term} (l : Conv s (pi u v)) : False := by
    obtain ⟨_,p,q⟩ := l.join
    obtain ⟨_,_,rfl,_,_⟩ := q.pi_inv
    cases p.fromSort
  induction m generalizing A B with
  | var => cases view d with | varAt l _ => cases l
  | sort => cases view d with | ax _ c => exact (apart c).elim
  | pi => cases view d with | prod _ _ _ c => exact (apart c).elim
  | lam => exact ⟨_,_,rfl⟩
  | app f a j _ =>
    cases view d with
    | app x _ _ =>
      obtain ⟨_,_,rfl⟩ := j x (fun _ l => h _ (.left l))
      exact (h _ .root).elim

/-- Every reduct can still take a weak-head step, even after steps
    that occur below binders and in arguments. -/
theorem strictDiverges (v : Independent F) (g : Stream F σ)
    (h : Tracks (app F (var 0))) (p : Tracks m)
    (d : D P [] (m.sub σ) s) (r : Red (m.sub σ) x) : ∃ y, Step x y := by
  have t := Subject.reduction d r
  cases x with
  | sort => exact (strictNoSort v g h p r).elim
  | pi => exact (strictBlocks v g h p (readyOf (WeakHead.standard r))).elim
  | var => cases view t with | varAt l _ => cases l
  | lam => exact (SortPaths.noLambda t).elim
  | app f a =>
    cases view t with
    | app u _ _ =>
      by_cases k : ∃ w, Step f w
      · obtain ⟨_,q⟩ := k
        exact ⟨_,.left q⟩
      · obtain ⟨_,_,rfl⟩ := headFun u (fun _ l => k ⟨_,l⟩)
        exact ⟨_,.root⟩

theorem everyReduct (i : Nat) (r : Red (U (run packet strict i)) x) :
    ∃ y, Step x y := by
  exact strictDiverges (NormalTelescope.closed strictR) ((runStream packet strict).suffixes i)
    ⟨_,.beta,.app (.app .var)⟩ (m := U (var 0)) ⟨_,.refl,.app (.app .var)⟩
    (Subject.sound (strictResult i).1) r

end FrontierResearch.Packet.Control
