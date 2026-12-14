import NeutralSupply

/-! An application with separately normalizable operands admits a representation,
even when its result first becomes a type after specialization. -/
namespace FrontierResearch.NeutralReflect
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open PrincipalSupply (WN)
open NormalTelescope (Rules Tel Supply ClosedSpecializes add arrSub dummy dummySort)
open NormalReturn (arr)
open ContextStep (sh)
open TwinStream (Head)
variable {e o p q : S} {Z : List (Tm S)}

theorem more (d : Supply P Z Γ σ) (n : NF a) (x : R P Γ a U) (c : Conv U (A.sub σ)) :
    Supply P (A :: Z) Γ (add a σ) where
  valid := d.valid
  nf := by
    rintro (_ | i) h
    · exact n
    · exact d.nf _ (Nat.lt_of_succ_lt_succ h)
  get := by
    intro i T k
    cases k with
    | zero => rw [sub_ren]; exact ⟨_, x, c⟩
    | succ h => rw [sub_ren]; exact d.get h

/-- A continuation that places its input inside the first product. -/
def box (s e : S) : Tm S := lam (sort s) (pi (sort e) (var 1))

theorem boxType (r : Rules P e) (w : Valid P .only Γ) (k : P.ax s t) :
    R P Γ (box s e) (arr (sort s) (sort e)) := by
  have a := w.sorts k
  exact .abs (s := e)
    (.prod ((w.extend a).sorts r.ax) (.wk (.start a) ((w.extend a).sorts r.ax)) (r.left _))
    (.prod a ((w.extend a).sorts r.ax) (r.rule _))

/-- A normal generic term may become a type *only after specialization*.
The extra parameter consumes it and forces it into a principal return. -/
theorem force (r : Rules P e) (z : Tel P Z) (d : Supply P Z Γ σ)
    (n : NF m) (x : R P Z m T) (u : NF T) (y : R P Z T (sort t))
    (c : Conv (T.sub σ) (sort s)) : Generated P Γ (m.sub σ) := by
  have l := NF.sort.down c
  have g := Subject.reduction (transport (Subject.sound y) (d.ordinary z)) l
  obtain ⟨_, k⟩ := NormalTelescope.hasAxiom g
  have a := boxType r d.valid k
  have v : R P Z (arr T (sort e)) (sort e) :=
    .prod y ((z.valid.extend y).sorts r.ax) (r.rule _)
  have nv : NF (arr T (sort e)) := .pi u .sort
  have eq : Conv (arr (sort s) (sort e)) ((arr T (sort e)).sub σ) := by
    rw [arrSub]
    exact .symm (.red (.pi l .refl))
  have b := more d (a := box s e) (.lam .sort (.pi .sort .var)) a eq
  have h : R P (arr T (sort e) :: Z) (app (var 0) (sh m)) (sort e) :=
    .app (B := sort e) (.start v) (.wk x v)
  have z' := z.cons nv v
  have nh : NF (app (var 0) (sh m)) := .app .var (n.ren _) (by intro _ _ k; cases k)
  have i := instanceGenerated r z' h nh b
  have t' := transport (Subject.sound h) (b.ordinary z')
  rw [sub, sh, sub_ren] at i t'
  change Generated P Γ (app (box s e) (m.sub σ)) at i
  have step : Head (app (box s e) (m.sub σ)) (pi (sort e) (sh (m.sub σ))) :=
    .cons .root .nil
  have p := i.follow step (a := sort e) .sort (Subject.sound (d.valid.sorts r.ax)) t'
  rwa [sh, inst_ren_succ] at p

theorem forceApp (r : Rules P e) (z : Tel P Z) (d : Supply P Z Γ σ)
    (x : R P Z X (sort p)) (y : R P (X :: Z) Y (sort q)) (rule : P.rule p q o)
    (nx : NF X) (ny : NF Y) (nf : NF f) (na : NF a)
    (uf : R P Γ f U) (ua : R P Γ a V)
    (cf : Conv U ((pi X Y).sub σ)) (ca : Conv V (X.sub σ))
    (cs : Conv ((Y.sub (lift σ)).inst a) (sort s)) :
    Generated P Γ (app f a) := by
  have h := Has.prod x y rule
  have l := Has.wk x h
  have d' := more d nf uf cf
  have b := more d' (A := sh X) na ua (by rw [sh, sub_ren]; exact ca)
  have z' := (z.cons (.pi nx ny) h).cons (nx.ren _) l
  let K := (Y.ren (under Nat.succ)).ren (under Nat.succ)
  have op := Has.wk (Has.start h) l
  have arg := Has.start l
  have w := Has.app (B := K) op arg
  have u : NF (K.inst (var 0)) :=
    ((ny.ren _).ren _).inst .var (by intro _ _ k; cases k)
  have t := instantiate (below (below y h) l) arg
  apply force r z' b (.app .var .var (by intro _ _ k; cases k)) w u t (s := s)
  rw [sub_inst]
  have eq : K.sub (lift (add a (add f σ))) = Y.sub (lift σ) := by
    unfold K
    rw [sub_ren, sub_ren]
    apply congrArg (fun g => Y.sub g)
    funext i
    cases i <;> rfl
  rw [eq]
  exact cs

theorem pair (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (nf : NF f) (na : NF a) (d : D P Γ (app f a) (sort s)) :
    Generated P Γ (app f a) := by
  have v : Valid P .only Γ := by obtain ⟨_, _, h⟩ := c; exact h.valid
  cases Uniqueness.view d with
  | @app _ _ A B _ df da eq =>
    rcases regular df with ⟨_, k⟩ | ⟨_, g⟩
    · cases k
    cases Uniqueness.view g with
    | prod x y rule _ =>
      obtain ⟨_, _, loc⟩ := NormalTelescope.context r test v
      obtain ⟨_, _, X, Y, i, u, j⟩ := NormalTelescope.representsPair
        (NormalTelescope.represent r test x) (NormalTelescope.represent r test y) loc
      have l := loc.moveTo i
      obtain ⟨_, h, p⟩ := (c.answer r test nf df).matched
      obtain ⟨_, w, q⟩ := (c.answer r test na da).matched
      exact forceApp r l.tel (l.supply v) u.typed j.typed rule u.nf j.nf nf na h w
        (p.trans (.symm (.red (u.product j rule).red))) (q.trans (.symm (.red u.red)))
        ((Conv.red (j.red.sub (single a))).trans eq)

/-- The two components can be normalized separately. Their application may
have arbitrarily long reductions, or no normal form at all. -/
inductive Shallow : Tm S → Prop where
  | nf {m : Tm S} : NF m → Shallow m
  | call {f a : Tm S} : NF f → NF a → Shallow (app f a)

def ReachesShallow (T : Tm S) := ∃ U, Red T U ∧ Shallow U

theorem parts (l : Red T (app f a)) (p : WN f) (q : WN a) : ReachesShallow T := by
  obtain ⟨_, k, x⟩ := p
  obtain ⟨_, j, y⟩ := q
  exact ⟨_, l.trans (.app k j), .call x y⟩

theorem shallow (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (h : Shallow m) (d : D P Γ m (sort s)) :
    R P Γ m (sort s) ∧ Generated P Γ m := by
  cases h with
  | nf n =>
    have x := (c.answer r test n d).sort
    exact ⟨x, generatedWN x ⟨_, .refl, n⟩⟩
  | call nf na =>
    refine ⟨?_, pair r test c nf na d⟩
    cases Uniqueness.view d with
    | app x y l =>
      obtain ⟨_, g, i⟩ := (c.answer r test nf x).matched
      obtain ⟨_, a, j⟩ := (c.answer r test na y).matched
      obtain ⟨_, p, q⟩ := i.join
      obtain ⟨_, _, rfl, u, b⟩ := q.pi_inv
      have t := NormalTelescope.applyConv (.reduce rfl g p) a (j.trans (.red u))
      exact .reduce rfl t (NF.sort.down ((Conv.red (b.sub (single _))).symm.trans l))

theorem reached (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (h : ReachesShallow m) (d : D P Γ m (sort s)) :
    Generated P Γ m ∧ ∃ U, Red m U ∧ R P Γ U (sort s) ∧ Generated P Γ U := by
  obtain ⟨_, l, u⟩ := h
  obtain ⟨x, z⟩ := shallow r test c u (Subject.reduction d l)
  exact ⟨z.before l, _, l, x, z⟩

theorem Built.add (r : Rules P e) (test : ClosedSpecializes P e)
    (b : Built P Γ) (h : ReachesShallow m) (d : R P Γ m (sort s)) : Built P (m :: Γ) :=
  .cons b d (reached r test (b.covered r test) h (Subject.sound d)).1

end FrontierResearch.NeutralReflect
