import FrontierResearch.Delay

namespace FrontierResearch.Budget
open Tm Regular Development Parallel
open Delay (advance)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m a f b A B T U L : Tm S} {s : S} {k j h q r : Nat} {σ : Nat → Tm S}

theorem compose (q k : Nat) (a : Tm S) : advance (q+k) a = advance k (advance q a) := by
  induction q generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ q i => rw [Nat.succ_add, advance, i]; rfl

theorem later (p : q ≤ k) (a : Tm S) : Red (advance q a) (advance k a) := by
  induction p with
  | refl => exact .refl
  | @step n _ i =>
    rw [compose n 1]
    exact i.trans (Par.id _).triangle.red

theorem mapRed (k : Nat) (p : Red a b) : Red (advance k a) (advance k b) := by
  induction k generalizing a b with
  | zero => exact p
  | succ _ i => exact i (mono p)

private theorem advRen (k : Nat) (a : Tm S) (ρ : Nat → Nat) :
    advance k (a.ren ρ) = (advance k a).ren ρ := by
  induction k generalizing a with
  | zero => rfl
  | succ _ i => rw [advance, renames, i]; rfl

private theorem advPi (k : Nat) (A B : Tm S) :
    advance k (pi A B) = pi (advance k A) (advance k B) := by
  induction k generalizing A B with
  | zero => rfl
  | succ _ i => rw [advance, dev, i]; rfl

private theorem advSort (k : Nat) (s : S) : advance k (sort s) = sort s :=
  (later (Nat.zero_le k) (sort s) : Red (sort s) _).fromSort

private theorem advInst (k : Nat) (B a : Tm S) :
    Red ((advance k B).inst (advance k a)) (advance k (B.inst a)) := by
  induction k generalizing B a with
  | zero => exact .refl
  | succ k i => exact .trans (i (dev B) (dev a)) (mapRed k (instantiates _ _))

/-- Only the mismatch which survives the first development needs a charge. -/
inductive Use (f : Tm S) (A : Tm S) (j : Nat) : Nat → Prop
  | other : (∀ L b, f ≠ lam L b) → Use f A j 0
  | direct {L b : Tm S} {h : Nat} : f = lam L b →
      Red (dev A) (advance (1+h) L) → Use f A j (j+h)

private theorem pay (h : Red (dev A) (advance (1+k) L)) (p : 1 ≤ q) :
    Red (advance q A) (advance (q+k) L) := by
  cases q with
  | zero => cases p
  | succ n =>
    rw [show n.succ + k = (1+k)+n by omega, compose (1+k)]
    exact mapRed n h

/-- R decorated with the cost of the exposed function spine. -/
inductive Grade (P : Spec S) : List (Tm S) → Tm S → Tm S → Nat → Prop
  | ax {s t : S} : P.ax s t → Grade P [] (sort s) (sort t) 0
  | start {Γ : List (Tm S)} {A : Tm S} {s : S} {k : Nat} : Grade P Γ A (sort s) k →
      Grade P (A :: Γ) (var 0) (A.ren Nat.succ) 0
  | wk {Γ : List (Tm S)} {m T A : Tm S} {s : S} {k j : Nat} :
      Grade P Γ m T k → Grade P Γ A (sort s) j →
      Grade P (A :: Γ) (m.ren Nat.succ) (T.ren Nat.succ) k
  | prod {Γ : List (Tm S)} {A B : Tm S} {s t u : S} {k j : Nat} :
      Grade P Γ A (sort s) k → Grade P (A :: Γ) B (sort t) j →
      P.rule s t u → Grade P Γ (pi A B) (sort u) 0
  | abs {Γ : List (Tm S)} {A b B : Tm S} {s : S} {k j : Nat} :
      Grade P (A :: Γ) b B k → Grade P Γ (pi A B) (sort s) j →
      Grade P Γ (lam A b) (pi A B) k
  | app {Γ : List (Tm S)} {f a A B : Tm S} {k j r : Nat} :
      Grade P Γ f (pi A B) k → Grade P Γ a A j → Use f A j r →
      Grade P Γ (app f a) (B.inst a) (k+r)
  | reduce {Γ : List (Tm S)} {m A B : Tm S} {k : Nat} :
      Grade P Γ m A k → Red A B → Grade P Γ m B k

theorem forget (h : Grade P Γ m T k) : R P Γ m T := by
  induction h with
  | ax h => exact .ax h
  | start _ i => exact .start i
  | wk _ _ i j => exact .wk i j
  | prod _ _ rule i j => exact .prod i j rule
  | abs _ _ i j => exact .abs i j
  | app _ _ _ i j => exact .app i j
  | reduce _ h i => exact .reduce rfl i h

private theorem charge (hf : R P Γ f (pi A B)) (j : Nat) : ∃ r, Use f A j r := by
  cases f with
  | lam L b =>
    obtain ⟨_, _, p, _, _⟩ := Repair.generation hf
    obtain ⟨_, _, e, r, _⟩ := p.pi_inv
    cases e
    obtain ⟨k, q⟩ := count r
    have d : Red A (advance k L) := Delay.bound q
    refine ⟨j+k, .direct rfl ?_⟩
    rw [Nat.add_comm 1, compose k 1]
    exact mono d
  | _ => exact ⟨0, .other (by intro _ _ e; cases e)⟩

theorem grade (h : R P Γ m T) : ∃ k, Grade P Γ m T k := by
  induction h with
  | ax g => exact ⟨_, .ax g⟩
  | start _ i => obtain ⟨_, a⟩ := i; exact ⟨_, .start a⟩
  | wk _ _ i j => obtain ⟨_, a⟩ := i; obtain ⟨_, b⟩ := j; exact ⟨_, .wk a b⟩
  | prod _ _ r i j => obtain ⟨_, a⟩ := i; obtain ⟨_, b⟩ := j; exact ⟨_, .prod a b r⟩
  | abs _ _ i j => obtain ⟨_, a⟩ := i; obtain ⟨_, b⟩ := j; exact ⟨_, .abs a b⟩
  | app hf _ i j =>
    obtain ⟨_, u⟩ := i
    obtain ⟨z, v⟩ := j
    obtain ⟨_, w⟩ := charge hf z
    exact ⟨_, .app u v w⟩
  | reduce _ _ r i => obtain ⟨_, a⟩ := i; exact ⟨_, .reduce a r⟩
  | conv bad => cases bad

/-- Exact images of q-fold developed declarations, in any valid R context. -/
structure Images (P : Spec S) (Γ Δ : List (Tm S)) (q : Nat) (σ : Nat → Tm S) : Prop where
  pos : 1 ≤ q
  valid : Valid P .only Δ
  vars : ∀ {i X}, Lookup Γ i X → R P Δ (σ i) ((advance q X).sub σ)

private theorem Images.more (e : Images P Γ Δ q σ) (p : q ≤ r) : Images P Γ Δ r σ where
  pos := Nat.le_trans e.pos p
  valid := e.valid
  vars v := .reduce rfl (e.vars v) ((later p _).sub _)

private theorem Images.tail (e : Images P (A :: Γ) Δ q σ) :
    Images P Γ Δ q (fun i => σ (i+1)) where
  pos := e.pos
  valid := e.valid
  vars h := by
    have g := e.vars (.succ h)
    rwa [advRen, sub_ren _ Nat.succ] at g

private theorem Images.up (e : Images P Γ Δ q σ) (h : R P Δ ((dev A).sub σ) (sort s)) :
    Images P (A :: Γ) (((dev A).sub σ) :: Δ) q (lift σ) where
  pos := e.pos
  valid := e.valid.extend h
  vars v := by
    cases v with
    | zero =>
      rw [advRen, sub_ren_succ]
      exact .reduce rfl (.start h) (((later e.pos _).sub σ).ren _)
    | succ l =>
      rw [advRen, sub_ren_succ]
      exact .wk (e.vars l) h

private def plug (σ : Nat → Tm S) (d : Tm S) := fun i => (lift σ i).inst d

private theorem plugSub (b d : Tm S) (σ : Nat → Tm S) :
    b.sub (plug σ d) = (b.sub (lift σ)).inst d := by
  rw [inst, sub_sub]; rfl

private theorem Images.withArg (e : Images P Γ Δ q σ) (g : R P Δ a ((advance q A).sub σ)) :
    Images P (A :: Γ) Δ q (plug σ a) where
  pos := e.pos
  valid := e.valid
  vars v := by
    cases v with
    | zero =>
      rw [advRen, plugSub, sub_ren_succ, inst_ren_succ]
      exact g
    | succ l =>
      rw [advRen, plugSub, sub_ren_succ, inst_ren_succ]
      simp only [plug, lift, inst_ren_succ]
      exact e.vars l

private def Body (P : Spec S) (Δ : List (Tm S)) (q k : Nat)
    (σ : Nat → Tm S) (m T : Tm S) :=
  ∀ {L b A B d}, m = lam L b → T = pi A B → R P Δ d ((advance q L).sub σ) →
    R P Δ ((dev b).sub (plug σ d)) ((advance (q+k) B).sub (plug σ d))

private def Output (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) (k : Nat) :=
  ∀ {Δ q σ}, Images P Γ Δ q σ →
    R P Δ ((dev m).sub σ) ((advance (q+k) T).sub σ) ∧ Body P Δ q k σ m T

private theorem wkBody (g : Body P Δ q k (fun i => σ (i+1)) m T) :
    Body P Δ q k σ (m.ren Nat.succ) (T.ren Nat.succ) := by
  intro L b A B d r s h
  cases m with
  | lam X y =>
    change lam _ _ = lam _ _ at r
    cases r
    cases T with
    | pi U V =>
      change pi _ _ = pi _ _ at s
      cases s
      rw [advRen, sub_ren _ Nat.succ] at h
      rw [renames, advRen, sub_ren, sub_ren]
      have w : (fun i => plug σ d (under Nat.succ i)) =
          plug (fun i => σ (i+1)) d := by
        funext i; cases i <;> rfl
      rw [w]
      exact g rfl rfl h
    | _ => cases s
  | _ => cases r

private theorem reduceBody (source : R P Γ m T) (g : Body P Δ q k σ m T) (r : Red T U) :
    Body P Δ q k σ m U := by
  intro L b A B d em eu hd
  cases em
  cases eu
  obtain ⟨_, _, st, _, _⟩ := Repair.generation source
  obtain ⟨_, _, rfl, _, _⟩ := st.pi_inv
  obtain ⟨_, _, eq, _, p⟩ := r.pi_inv
  cases eq
  exact .reduce rfl (g rfl rfl hd) ((mapRed _ p).sub _)

private theorem resultPath (p : 1 ≤ q) (B a : Tm S) :
    Red ((advance q B).inst (dev a)) (advance q (B.inst a)) :=
  .trans (Root.arg _ (later p a)) (advInst q B a)

/-- The contracting branch uses only the body conclusion of the function. -/
private theorem applyAt (i : Output P Γ f (pi A B) k) (j' : Output P Γ a A j)
    (u : Use f A j r) (e : Images P Γ Δ q σ) :
    R P Δ ((dev (app f a)).sub σ) ((advance (q+(k+r)) (B.inst a)).sub σ) := by
  have ha := (j' e).1
  apply Has.reduce rfl _ ((resultPath (Nat.le_trans e.pos (Nat.le_add_right _ _)) B a).sub σ)
  rw [sub_inst]
  cases u with
  | other no =>
    have hf := (i e).1
    rw [advPi, sub] at hf
    have ne : dev (app f a) = app (dev f) (dev a) := by
      cases f with
      | lam L b => exact False.elim (no L b rfl)
      | _ => rfl
    rw [ne]
    have p := later (Nat.le_max_left (q+k) (q+j)) A
    have t := later (Nat.le_max_right (q+k) (q+j)) A
    exact .app (.reduce rfl hf (.pi (p.sub _) .refl)) (.reduce rfl ha (t.sub _))
  | @direct L b h eq w =>
    subst f
    have d := Has.reduce rfl ha ((pay w (Nat.le_trans e.pos (Nat.le_add_right _ j))).sub σ)
    have v := (i (e.more (show q ≤ q+j+h by omega))).2 rfl rfl d
    rw [plugSub, plugSub, show q+j+h+k = q+(k+(j+h)) by omega] at v
    rw [dev, sub_inst]
    exact v

/-- The only additional obligation. A retained abstraction needs its
    original product premise with a further developed codomain. -/
def Products (P : Spec S) :=
  ∀ Γ X Y s (σ : Nat → Tm S),
    R P Γ (pi X ((dev Y).sub σ)) (sort s) →
    R P Γ (pi X ((dev (dev Y)).sub σ)) (sort s)

theorem products (ep : EP P) : Products P := by
  intro Γ X Y s σ h
  have p := (Par.id (dev Y)).triangle.red.sub σ
  exact Repair.exactSort (Repair.drop (ep _ _ _ (Subject.reduction (Subject.sound h) (.pi .refl p))))

private theorem repeatProduct (restore : Products P) (p : 1 ≤ r)
    (h : R P Γ (pi A ((dev B).sub σ)) (sort s)) :
    R P Γ (pi A ((advance r B).sub σ)) (sort s) := by
  induction p with
  | refl => exact h
  | @step n prev ih =>
    cases n with
    | zero => cases prev
    | succ n =>
      rw [compose n 1] at ih
      rw [compose n.succ 1, compose n 1]
      exact restore _ _ (advance n B) _ _ ih

private theorem asSort (h : Output P Γ m (sort s) k) (e : Images P Γ Δ q σ) :
    R P Δ ((dev m).sub σ) (sort s) := by
  have v := (h e).1
  rw [advSort] at v
  exact v

private theorem keep (restore : Products P) (e : Images P Γ Δ q σ)
    (i : Output P (A :: Γ) b B k) (hp : R P Δ ((dev (pi A B)).sub σ) (sort s)) :
    R P Δ ((dev (lam A b)).sub σ) ((advance (q+k) (pi A B)).sub σ) := by
  change R _ _ (pi ((dev A).sub σ) ((dev B).sub (lift σ))) _ at hp
  obtain ⟨_, ha⟩ := domain hp
  have g := (i (e.up ha)).1
  have p : 1 ≤ q+k := Nat.le_trans e.pos (Nat.le_add_right _ _)
  have h := repeatProduct restore p hp
  rw [advPi, sub]
  exact .reduce rfl (.abs g h) (.pi ((later p A).sub _) .refl)

private theorem output (restore : Products P) (g : Grade P Γ m T k) :
    Output P Γ m T k := by
  induction g with
  | ax a =>
    intro Δ q σ e
    rw [advSort]
    exact ⟨e.valid.sorts a, fun he => by cases he⟩
  | start =>
    intro Δ q σ e
    exact ⟨e.vars .zero, fun he => by cases he⟩
  | wk _ _ i _ =>
    intro Δ q σ e
    refine ⟨?_, wkBody (i e.tail).2⟩
    rw [renames, advRen, sub_ren _ Nat.succ, sub_ren _ Nat.succ]
    exact (i e.tail).1
  | prod _ _ rule i j =>
    intro Δ q σ e
    have a := asSort i e
    rw [advSort]
    exact ⟨.prod a (asSort j (e.up a)) rule, fun he => by cases he⟩
  | abs _ _ i j =>
    intro Δ q σ e
    refine ⟨keep restore e i (asSort j e), ?_⟩
    intro L b A B d r t hd
    cases r
    cases t
    exact (i (e.withArg hd)).1
  | app _ _ u i j =>
    intro Δ q σ e
    exact ⟨applyAt i j u e, fun he => by cases he⟩
  | reduce g r i =>
    intro Δ q σ e
    exact ⟨.reduce rfl (i e).1 ((mapRed _ r).sub _), reduceBody (forget g) (i e).2 r⟩

theorem exactType (restore : Products P) (g : Grade P Γ m T k) (e : Images P Γ Δ q σ) :
    R P Δ ((dev m).sub σ) ((advance (q+k) T).sub σ) :=
  (output restore g e).1

theorem identityImages (v : Valid P .only Γ) : Images P Γ Γ 1 var where
  pos := Nat.le_refl _
  valid := v
  vars h := by
    rw [sub_id]
    exact .reduce rfl (v.vars h) (Par.id _).triangle.red

/-- Count declaration changes by maximum, not sum. More generally q may
    be any positive index to which every target variable can reduce. -/
theorem extendImages (e : Images P Γ Δ q var)
    (p : Rounds h A B) (hb : R P Δ B (sort s)) :
    Images P (A :: Γ) (B :: Δ) (max q h) var where
  pos := Nat.le_trans e.pos (Nat.le_max_left _ _)
  valid := e.valid.extend hb
  vars l := by
    rw [sub_id]
    cases l with
    | zero =>
      rw [advRen]
      have r := (Delay.bound p).trans (later (Nat.le_max_right q h) A)
      exact .reduce rfl (.start hb) (r.ren _)
    | succ g =>
      rw [advRen]
      have r := (e.more (Nat.le_max_left q h)).vars g
      rw [sub_id] at r
      exact .wk r hb

theorem fromNarrow (n : Application.Narrow P Γ Δ) (v : Valid P .only Γ) :
    ∃ q, Images P Γ Δ q var := by
  induction n with
  | same => exact ⟨1, identityImages v⟩
  | @cons Ξ Ψ X Y t _ r h i =>
    have old : Valid P .only Ξ := by
      have g := v.vars (Lookup.zero (A := X))
      generalize e : (var 0 : Tm S) = m, d : X.ren Nat.succ = T at g
      clear e d
      generalize w : X :: Ξ = Ω at g
      clear v
      induction g with
      | ax => cases w
      | start a | wk _ a => cases w; exact valid a
      | prod _ _ _ u _ | app _ _ u _ | conv _ _ _ _ u _ | reduce _ _ _ u => exact u w
      | abs _ _ _ u => exact u w
    obtain ⟨_, e⟩ := i old
    obtain ⟨_, p⟩ := count r
    exact ⟨_, extendImages e p h⟩

theorem narrowed (ep : EP P) (g : Grade P Γ m T k) (e : Images P Γ Δ q var) :
    R P Δ (dev m) (advance (q+k) T) := by
  have h := exactType (products ep) g e
  rwa [sub_id, sub_id] at h

/-- No existential over the output, and no context change in the test. -/
def Fixed (P : Spec S) :=
  ∀ Γ m T k, Grade P Γ m T k → R P Γ (dev m) (advance (1+k) T)

theorem criterion : EP P ↔ Fixed P := by
  constructor
  · intro ep Γ m T k g
    exact narrowed ep g (identityImages (valid (forget g)))
  · intro fix
    apply Parallel.criterion.mpr
    intro Γ m T U h p
    obtain ⟨k, g⟩ := grade h
    exact ⟨_, _, p.triangle.red, later (Nat.zero_le (1+k)) T, fix _ _ _ _ g⟩

theorem productCriterion : EP P ↔ Products P := by
  refine ⟨products, fun h => criterion.mpr ?_⟩
  intro Γ m T k g
  have r := exactType h g (identityImages (valid (forget g)))
  rwa [sub_id, sub_id] at r

theorem steps (r : Nat) (T : Tm S) : Rounds r T (advance r T) := by
  induction r generalizing T with
  | zero => exact .zero
  | succ _ i => exact .next (Par.id _).triangle (i _)


namespace Control
open Delay

/-- C007 attains the upper bound with the initial context parameter one. -/
theorem family (n : Nat) : Grade Delay.P [] (term (n+1)) (result (n+1)) n := by
  have a : Grade Delay.P [] star star 0 := .ax trivial
  have v := (valid (forget a)).extend (forget a)
  let L := slow (n+1)
  obtain ⟨_, u⟩ := grade (slowR v (n+1))
  have g : Grade Delay.P [star] (lam L (var 0)) (pi star (L.ren Nat.succ)) 0 :=
    .reduce (.abs (.start u) (.prod (u := ()) u (.wk u u) trivial))
      (.pi (fastEnough (n+1)).red .refl)
  have w : Red (dev star) (advance (1+n) L) := by
    rw [Nat.add_comm 1 n]
    exact Delay.bound (fastEnough (n+1))
  have arg : Grade Delay.P [star] star star 0 := .wk a a
  have c := Grade.app g arg (.direct rfl w)
  rw [inst_ren_succ, Nat.zero_add, Nat.zero_add] at c
  exact .abs c (.prod (u := ()) a u trivial)

theorem sharp (n : Nat) :
    R Delay.P [] (dev (term (n+1))) (advance (1+n) (result (n+1))) ∧
    ∀ r, r < 1+n → ¬ R Delay.P [] (dev (term (n+1))) (advance r (result (n+1))) := by
  rw [Nat.add_comm 1 n]
  constructor
  · obtain ⟨p, g⟩ := upper (n+1)
    exact .reduce rfl g (Delay.bound p)
  · intro r lt g
    exact Nat.not_le_of_lt lt (lower .refl (steps _ _) g)

end Control

end FrontierResearch.Budget
