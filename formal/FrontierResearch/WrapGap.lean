import FrontierResearch.FreshDomain

namespace FrontierResearch.WrapGap
open Tm Root Regular Spines Alternating Interval FreshSpine NeutralImage Uniqueness
universe u
variable {S : Type u} {P : Spec S} {I : Bounds P} {Γ Δ : List (Tm S)}
  {m f a A B E T X Y : Tm S} {t s : S} {xs : List (Tm S)}

/-- A list of domains from the original context. The result refers
    to the one fresh variable, bypassing every function parameter. -/
def series : List (Tm S) → Tm S
  | [] => var 0
  | A :: rest => pi (A.ren Nat.succ) ((series rest).ren Nat.succ)

def Return (t : S) (xs : List (Tm S)) := pi (sort t) (series xs)

/-- Even an unsorted display is adequate. Only its common reduct
    with an actual product type needs an ordinary sorting. -/
private theorem advance (d : D P Γ m T) (c : Conv T (pi A E)) (g : D P Γ f X)
    (e : Conv X A) : ∃ Y, D P Γ (app m f) Y ∧ Conv Y (E.inst f) := by
  obtain ⟨_, r, p⟩ := c.join
  obtain ⟨_, _, rfl, l, q⟩ := p.pi_inv
  rcases regular d with ⟨_, rfl⟩ | ⟨_, h⟩
  · cases r.fromSort
  have prod := Subject.reduction h r
  obtain ⟨_, v⟩ := Regular.domain prod
  exact ⟨_, .app (.conv rfl d prod (.red r)) (.conv rfl g v (e.trans (.red l))),
    convSub (.symm (.red q)) (single f)⟩

private theorem fresh (d : D P Γ m T) (y : D P Γ T (sort s)) (c : Conv T (pi (sort t) E)) :
    ∃ p Y, D P Γ (sort t) (sort p) ∧
      D P (sort t :: Γ) (app (m.ren Nat.succ) (var 0)) Y ∧ Conv Y E := by
  obtain ⟨_, r, p⟩ := c.join
  obtain ⟨_, _, rfl, l, _⟩ := p.pi_inv
  cases l.fromSort
  obtain ⟨_, v⟩ := Regular.domain (Subject.reduction y r)
  obtain ⟨_, b, e⟩ := advance (.wk d v) (convRen c Nat.succ) (.start v) (.red .refl)
  have q : (E.ren (Tm.under Nat.succ)).inst (var 0) = E := by
    rw [inst, sub_ren]
    have w : (fun i => single (var 0 : Tm S) (Tm.under Nat.succ i)) = var := by
      funext i; cases i <;> rfl
    rw [w, sub_id]
  rw [q] at e
  exact ⟨_, _, v, b, e⟩

/-- A domain may admit lambdas. We need only that its upper
    arguments in the test context already belong to the lower class. -/
def Agrees (I : Bounds P) (Γ : List (Tm S)) (A : Tm S) :=
  ∀ {f X}, I.hi ⟨Γ,f,X⟩ → Conv X A → I.lo ⟨Γ,f,X⟩

private theorem after (k : Tight I) (v : Valid P .only Γ) (h : D P Γ (sort t) (sort s))
    (d : D P (sort t :: Γ) m T) (c : Conv T (series xs)) (z : Stuck a)
    (ok : ∀ A ∈ xs, Agrees I Γ A)
    (g : Test P (usePool I.lo) Γ (m.inst a) ((series xs).inst a)) :
    Test P (usePool I.hi) Γ (m.inst a) ((series xs).inst a) := by
  induction xs generalizing m T with
  | nil =>
    have b : Stuck m := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨_, _, _, r, _⟩ := expose d bad
      exact variableNotPi 0 (toPiOfConv c.symm ⟨_, _, r⟩)
    have w : SafeMap (single a) := by
      rintro (_|i)
      · exact z
      · exact variableStuck _
    apply fromEmpty v k.exactly.2 _ g.empty
    intro A B r
    obtain ⟨_, _, u⟩ := NeutralImage.reflect w r
    exact b u
  | cons A rest ih =>
    have eq : (series (A :: rest)).inst a =
        pi A (((series rest).inst a).ren Nat.succ) := by
      simp only [series, inst, sub, sub_ren_succ]
      rw [sub_ren]
      simp only [single, sub_id]
    rw [eq] at g ⊢
    intro args V path
    cases path with
    | nil l => exact changeH g.empty l
    | @cons _ f X Y _ _ _ l w b u p =>
      have y := piParts l
      have low := ok A (.head _) u y.1.symm
      obtain ⟨_, dm, q⟩ := advance d c (.wk b h) (convRen y.1.symm Nat.succ)
      rw [inst_ren_succ] at q
      have e := convSub y.2 (single f)
      rw [← inst, inst_ren_succ, ← inst] at e
      have r : Test P (usePool I.lo) Γ (app (m.inst a) f) (Y.inst f) :=
        fun _ _ s => g (.cons l w b low s)
      have step := ih dm q (fun U m => ok U (.tail _ m))
      have appEq : (app m (f.ren Nat.succ)).inst a = app (m.inst a) f := by
        change app (m.inst a) ((f.ren Nat.succ).inst a) = _
        rw [inst_ren_succ]
      rw [appEq] at step
      intro _ red
      exact step (r.change e.symm) (p.change e) red

private theorem seriesRen (xs : List (Tm S)) (ρ : Nat → Nat) :
    (series xs).ren (Tm.under ρ) = series (xs.map (·.ren ρ)) := by
  induction xs with
  | nil => rfl
  | cons A rest ih =>
    simp only [series, List.map]
    rw [← ih]
    simp only [ren, ren_ren]
    rfl

theorem agree (k : Tight I) (c : Conv T (Return t xs))
    (ok : ∀ ⦃Δ ρ⦄, Future P Γ Δ ρ → ∀ A ∈ xs, Agrees I Δ (A.ren ρ)) :
    I.hi ⟨Γ,m,T⟩ ↔ I.lo ⟨Γ,m,T⟩ := by
  refine ⟨fun h => ?_, fun h => I.sub h⟩
  obtain ⟨d, ⟨_, y⟩, g⟩ := k.exactly.2 h
  refine k.exactly.1 ⟨d, ⟨_, y⟩, ?_⟩
  intro Δ ρ w
  have e : Conv (T.ren ρ) (Return t (xs.map (·.ren ρ))) := by
    have q := convRen c ρ
    simp only [Return, ren, seriesRen] at q ⊢
    exact q
  have f := (g w).change e
  apply Test.change _ e.symm
  intro args V path
  cases path with
  | nil l => exact changeH f.empty l
  | @cons _ a X Y _ _ _ l b da u p =>
    have z := piParts l
    have st : Stuck a := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨_, _, _, r, _⟩ := expose da bad
      obtain ⟨_, _, q⟩ := toPiOfConv z.1 ⟨_, _, r⟩
      cases q.fromSort
    have low := lower k.exactly.1 k.exactly.2 u st
    have t1 : Test P (usePool I.lo) Δ (app (m.ren ρ) a) (Y.inst a) :=
      fun _ _ q => f (.cons l b da low q)
    obtain ⟨_, _, hy, dm, r⟩ := fresh (w.ordinary d) (w.ordinary y) e
    have t2 := after k w.valid hy dm r st (by
      intro B i
      obtain ⟨A, j, rfl⟩ := List.mem_map.mp i
      exact ok w A j)
    have eq : (app ((m.ren ρ).ren Nat.succ) (var 0)).inst a = app (m.ren ρ) a := by
      change app (((m.ren ρ).ren Nat.succ).inst a) a = _
      rw [inst_ren_succ]
    rw [eq] at t2
    have u1 := convSub z.2 (single a)
    intro _ red
    exact t2 (t1.change u1.symm) (p.change u1) red

/-- In particular, a free type variable may support a functional argument. -/
theorem identityDomain (k : Tight I) (i : Nat)
    (c : Conv T (Return t [pi (var i) (var (i+1))])) :
    I.hi ⟨Γ,m,T⟩ ↔ I.lo ⟨Γ,m,T⟩ := by
  apply agree k c
  intro Δ ρ _ A h
  simp only [List.mem_singleton] at h
  subst A
  intro f X u d
  exact (FreshDomain.one k d (variableNotPi _) (variableNotPi _)).mp u

end FrontierResearch.WrapGap
