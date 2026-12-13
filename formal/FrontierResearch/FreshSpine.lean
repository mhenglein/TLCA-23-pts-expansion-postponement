import FrontierResearch.Uniqueness
import FrontierResearch.NeutralImage
import FrontierResearch.Interval

namespace FrontierResearch.FreshSpine
open Tm Root Regular Spines Alternating NeutralImage Uniqueness
universe u
variable {S : Type u} {P : Spec S} {L U : Pool S} {Γ Δ : List (Tm S)}
  {m a A E T X Y V : Tm S} {σ : Nat → Tm S} {n : Nat}

/-- Follow the codomains of product reducts without instantiating them.
    At depth n the variables with indices below n were bound on this path. -/
inductive Risk : Nat → Tm S → Prop
  | product {n : Nat} {T A E : Tm S} : Red T (pi A E) → ToPi A → Risk n T
  | bound {n i : Nat} {T A E : Tm S} : Red T (pi A E) → Red A (var i) → i < n → Risk n T
  | next {n : Nat} {T A E : Tm S} : Red T (pi A E) → Risk (n+1) E → Risk n T

theorem variableOnly {i : Nat} (r : Red (var i) T) : T = var i :=
  r.preserve (Q := fun z => z = var i) (by rintro _ _ rfl g; cases g; rfl) rfl

theorem variableStuck (i : Nat) : Stuck (var i : Tm S) :=
  fun r => by cases variableOnly r

theorem variableNotPi (i : Nat) : ¬ ToPi (var i : Tm S) := by
  rintro ⟨_, _, p⟩
  cases variableOnly p

theorem toPiOfConv (c : Conv T V) (h : ToPi V) : ToPi T := by
  obtain ⟨_, _, r⟩ := h
  obtain ⟨_, k, w⟩ := (c.trans (.red r)).join
  obtain ⟨_, _, rfl, _⟩ := w.pi_inv
  exact ⟨_, _, k⟩

/-- Use ordinary subject reduction only. The type in the original
    context can be reduced to an ordinarily sorted product. -/
theorem expose (d : D P Γ m T) (h : ¬ Stuck m) :
    ∃ A E s, Red T (pi A E) ∧ D P Γ (pi A E) (sort s) := by
  apply Classical.byContradiction
  intro no
  apply h
  intro K b p
  cases view (Subject.reduction d p) with
  | abs _ z c =>
    obtain ⟨_, l, r⟩ := c.join
    obtain ⟨_, _, rfl, _⟩ := l.pi_inv
    exact no ⟨_, _, _, r, Subject.reduction z l⟩

theorem fromEmpty (v : Valid P .only Δ) (u : Incl U (F P L))
    (k : Stuck m) (h : Handles P Δ m T) : Test P (usePool U) Δ m T := by
  intro args V path
  induction path generalizing m with
  | nil c => exact changeH h c
  | cons c _ _ z _ ih =>
    obtain ⟨l, r⟩ := neutralStep k (changeH h c) (((u z).2.2.here v).empty)
    exact ih l r

theorem lower (l : Incl (F P U) L) (u : Incl U (F P L))
    (h : U ⟨Δ,a,X⟩) (k : Stuck a) : L ⟨Δ,a,X⟩ := by
  have g := u h
  refine l ⟨g.1, g.2.1, ?_⟩
  intro Ξ ρ w
  have b : Stuck (a.ren ρ) := by
    intro K c p
    obtain ⟨_, _, r⟩ := GapTerm.reflect p
    exact k r
  exact fromEmpty w.valid u b (g.2.2 w).empty

private def plug (σ : Nat → Tm S) (a : Tm S) := fun i => (lift σ i).inst a

private theorem old (σ : Nat → Tm S) (a : Tm S) (i : Nat) :
    plug σ a (i+1) = σ i := inst_ren_succ _ _

private theorem under (h : SafeMap σ) (k : Stuck a) : SafeMap (plug σ a) := by
  rintro (_ | i)
  · exact k
  · rw [old]; exact h i

/-- Only old arguments can already supply products. Original free
    variables will still map to variables at any depth. -/
def Prefix (n : Nat) (σ : Nat → Tm S) := ∀ i, ToPi (σ i) → i < n

private theorem extend (h : Prefix n σ) (a : Tm S) : Prefix (n+1) (plug σ a) := by
  rintro (_ | i) p
  · exact Nat.zero_lt_succ _
  · rw [old] at p; exact Nat.succ_lt_succ (h i p)

private def fresh (m : Tm S) := app (m.ren Nat.succ) (var 0)

private theorem atFresh {s : S} (d : D P Γ m T) (r : Red T (pi A E))
    (g : D P Γ (pi A E) (sort s)) : D P (A :: Γ) (fresh m) E := by
  have f := Has.conv rfl d g (.red r)
  have eq : (E.ren (Tm.under Nat.succ)).inst (var 0) = E := by
    rw [inst, sub_ren]
    have w : (fun i => single (var 0 : Tm S) (Tm.under Nat.succ i)) = var := by
      funext i; cases i <;> rfl
    rw [w, sub_id]
  cases view g with
  | prod b _ _ _ =>
    have h : D P (A :: Γ) (fresh m) ((E.ren (Tm.under Nat.succ)).inst (var 0)) :=
      .app (.wk f b) (.start b)
    rwa [eq] at h

private theorem actual (m a : Tm S) (σ : Nat → Tm S) :
    (fresh m).sub (plug σ a) = app (m.sub σ) a := by
  rw [fresh, sub, sub_ren]
  simp only [old]; rfl

private theorem domain (k : SafeMap σ) (p : Prefix n σ) (no : ¬ Risk n T)
    (r : Red T (pi A E)) (c : Conv (A.sub σ) X) (d : D P Δ a X) : Stuck a := by
  apply Classical.byContradiction
  intro h
  obtain ⟨_, _, _, w, _⟩ := expose d h
  rcases product k (toPiOfConv c ⟨_, _, w⟩) with g | ⟨i, e, b⟩
  · exact no (.product r g)
  · exact no (.bound r e (p i b))

/-- Consume a list in the target. Each step also applies the original
    head to a new variable in the source context. No typing of σ is used. -/
theorem transfer (l : Incl (F P U) L) (u : Incl U (F P L)) (v : Valid P .only Δ)
    (k : SafeMap σ) (p : Prefix n σ) (d : D P Γ m T) (no : ¬ Risk n T)
    (g : Test P (usePool L) Δ (m.sub σ) (T.sub σ)) :
    Test P (usePool U) Δ (m.sub σ) (T.sub σ) := by
  intro args V w
  induction args generalizing Γ m T n σ with
  | nil =>
    cases w with
    | nil c => exact changeH g.empty c
  | cons a rest ih =>
    by_cases z : Stuck (m.sub σ)
    · exact fromEmpty v u z g.empty w
    have h : ¬ Stuck m := by
      intro b
      apply z
      intro A e r
      obtain ⟨_, _, t⟩ := reflect k r
      exact b t
    obtain ⟨A, E, s, r, j⟩ := expose d h
    cases w with
    | @cons _ _ X Y _ _ _ c b e x tail =>
      have parts := piParts (A := A.sub σ) (B := E.sub (lift σ))
        ((Conv.red (r.sub σ)).symm.trans c)
      have stuck : Stuck a := domain k p no r parts.1 e
      have y := lower l u x stuck
      have eq : Conv (E.sub (plug σ a)) (Y.inst a) := by
        have subEq : E.sub (plug σ a) = (E.sub (lift σ)).inst a := by
          rw [inst, sub_sub]; rfl
        rw [subEq]
        exact convSub parts.2 (single a)
      have ag : Test P (usePool L) Δ (app (m.sub σ) a) (Y.inst a) :=
        fun _ _ path => g (.cons c b e y path)
      have step := ih (under k stuck) (extend p a) (atFresh d r j)
        (fun w => no (.next r w))
      rw [actual] at step
      exact step (ag.change eq.symm) (tail.change eq)

/-- Only the two test implications are required. -/
theorem necessary (l : Incl (F P U) L) (u : Incl U (F P L))
    (h : U ⟨Γ,m,T⟩) (bad : ¬ L ⟨Γ,m,T⟩) : Risk 0 T := by
  apply Classical.byContradiction
  intro no
  have d := u h
  apply bad
  refine l ⟨d.1, d.2.1, ?_⟩
  intro Δ ρ w
  let σ := fun i => (var (ρ i) : Tm S)
  have p : Prefix 0 σ := fun i a => (variableNotPi (ρ i) a).elim
  have k : SafeMap σ := fun _ => variableStuck _
  have g : Test P (usePool L) Δ (m.ren ρ) (T.ren ρ) := d.2.2 w
  change Test P (usePool U) Δ (m.ren ρ) (T.ren ρ)
  rw [ren_as_sub, ren_as_sub] at g ⊢
  exact transfer l u w.valid k p d.1 no g

theorem tight {I : Interval.Bounds P} (t : Interval.Tight I)
    (g : Interval.Gap I ⟨Γ,m,T⟩) : Risk 0 T :=
  necessary t.exactly.1 t.exactly.2 g.1 g.2

theorem canonical (g : Pivotal.Gap P ⟨Γ,m,T⟩) : Risk 0 T :=
  necessary (close P) (fun _ a => a) g.1 g.2

end FrontierResearch.FreshSpine
