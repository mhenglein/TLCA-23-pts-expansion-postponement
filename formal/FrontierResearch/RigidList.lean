import FrontierResearch.Barrier
import FrontierResearch.SortPaths

namespace FrontierResearch.RigidList
open Tm Regular Uniqueness Spines Alternating Interval RuleColour RuleRoute Barrier
universe u
variable {S : Type u} {P : Spec S} {I : Bounds P} {s p q r t : S}
  {Γ Δ Ξ : List (Tm S)} {T A X E a : Tm S} {σ : Nat → Tm S}

/-- The strongly connected component containing s. -/
def Together (P : Spec S) (s p : S) := Reach P s p ∧ Reach P p s

/-- The rule can bind a variable of type t, with the result and the
    codomain still in the component. The domain sort u may lie outside. -/
def Binds (P : Spec S) (s t : S) :=
  ∃ u v r, P.ax t u ∧ P.rule u v r ∧ Together P s r ∧ Together P s v

def Opportunity (P : Spec S) (s : S) :=
  ∃ t, Together P s t ∧ (SortPaths.Active P t ∨ Binds P s t)

/-- A variable with a declaration convertible to a sort in this
    component can only be replaced by another variable. -/
def Rigid (P : Spec S) (s : S) (Γ : List (Tm S)) (σ : Nat → Tm S) :=
  ∀ ⦃i A t⦄, Lookup Γ i A → Conv A (sort t) → Together P s t → ∃ j, σ i = var j

def Transfer (I : Bounds P) (s : S) (Γ : List (Tm S)) (T : Tm S) :=
  ∀ ⦃Δ σ⦄, MapTo P .ordinary Γ Δ σ → Rigid P s Γ σ → ∀ ⦃args U⦄,
    Spine P (usePool I.hi) Δ (T.sub σ) args U → Spine P (usePool I.lo) Δ (T.sub σ) args U

private theorem outside (min : Bottom P (Live I) s) (h : D P Γ T (sort p))
    (f : Reach P s p) (n : ¬ Reach P p s) : Clear I Γ T := by
  apply dead h
  exact fun _ w l => n (w.trans (min (f.trans w) l))

/-- At the domain we only need to compose with a future renaming. -/
theorem lowerAt (k : Tight I) (g : Transfer I s Γ A) (e : MapTo P .ordinary Γ Δ σ)
    (v : Rigid P s Γ σ) (c : Conv X (A.sub σ)) (h : I.hi ⟨Δ,a,X⟩) :
    I.lo ⟨Δ,a,X⟩ := by
  have u := k.exactly.2 h
  refine k.exactly.1 ⟨u.1, u.2.1, ?_⟩
  intro Ξ ρ w args U path y b
  apply u.2.2 w _ b
  have f : MapTo P .ordinary Γ Ξ (fun i => (σ i).ren ρ) := by
    refine ⟨⟨fun r => Subject.sound (w.valid.sorts r),
      fun l => Subject.sound (w.valid.vars l)⟩, ?_⟩
    intro i L l
    rw [← ren_sub]
    exact w.ordinary (e.vars l)
  have z : Rigid P s Γ (fun i => (σ i).ren ρ) := by
    intro i L p l q t
    obtain ⟨j, eq⟩ := v l q t
    exact ⟨ρ j, congrArg (Tm.ren ρ) eq⟩
  have d := convRen c ρ
  rw [ren_sub] at d
  exact (g f z (path.change d.symm)).change d

private def plug (σ : Nat → Tm S) (a : Tm S) := fun i => (lift σ i).inst a

private theorem plugSub (E a : Tm S) (σ : Nat → Tm S) :
    E.sub (plug σ a) = (E.sub (lift σ)).inst a := by
  rw [inst, sub_sub]; rfl

private theorem plugMap (e : MapTo P .ordinary Γ Δ σ) (d : D P Δ a (A.sub σ)) :
    MapTo P .ordinary (A :: Γ) Δ (plug σ a) := by
  refine ⟨e.valid, ?_⟩
  intro i L h
  cases h with
  | zero => rw [plugSub, sub_ren_succ, inst_ren_succ]; exact d
  | succ l =>
    rw [plugSub, sub_ren_succ, inst_ren_succ]
    simp only [plug, lift, inst_ren_succ]
    exact e.vars l

private theorem unshift (c : Conv (A.ren Nat.succ) (sort t)) : Conv A (sort t) := by
  have d : Conv ((A.ren Nat.succ).inst (sort t)) (sort t) := convSub c (single (sort t))
  rwa [inst_ren_succ] at d

/-- A new failure of rigidity has to come from the most recent binder. -/
theorem plugRigid (n : ¬ Opportunity P s) (d : D P Γ A (sort p)) (rule : P.rule p q r)
    (hr : Together P s r) (hq : Together P s q) (v : Rigid P s Γ σ) :
    Rigid P s (A :: Γ) (plug σ a) := by
  intro i L t l c h
  cases l with
  | zero =>
    obtain ⟨_, w, b⟩ := (unshift c).join
    rw [b.fromSort] at w
    cases view (Subject.reduction d w) with
    | ax ax u =>
      cases sortEq u
      exact (n ⟨t, h, .inr ⟨_, _, _, ax, rule, hr, hq⟩⟩).elim
  | succ l =>
    simp only [plug, lift, inst_ren_succ]
    exact v l (unshift c) h

private theorem productAt (k : Tight I) (min : Bottom P (Live I) s)
    (n : ¬ Opportunity P s) (hr : Together P s r) (d : D P Γ A (sort p))
    (b : D P (A :: Γ) E (sort q)) (rule : P.rule p q r)
    (g : Transfer I s Γ A) (f : Transfer I s (A :: Γ) E) : Transfer I s Γ (pi A E) := by
  intro Δ σ e v args U path
  cases path with
  | nil c => exact .nil c
  | @cons _ j X Y _ _ _ c l w h tail =>
    obtain ⟨u, y⟩ := piParts (A := A.sub σ) (B := E.sub (lift σ)) c
    have z : D P Δ j (A.sub σ) := .conv rfl w (transport d e) u.symm
    have m := plugMap e z
    have eq : Conv (E.sub (plug σ j)) (Y.inst j) := by
      rw [plugSub]; exact convSub y (single j)
    refine .cons c l w (lowerAt k g e v u.symm h) ?_
    have toQ := hr.1.trans (show Reach P r q from ⟨_, .cod .nil rule⟩)
    apply Spine.change eq.symm
    by_cases ret : Reach P q s
    · exact f m (plugRigid n d rule hr ⟨toQ,ret⟩ v) (tail.change eq)
    · exact outside min b toQ ret m (tail.change eq)

theorem transfer (k : Tight I) (min : Bottom P (Live I) s) (n : ¬ Opportunity P s)
    (h : D P Γ T (sort p)) (f : Reach P s p) : Transfer I s Γ T := by
  induction T generalizing Γ p with
  | sort t => exact fun _ _ e _ => leaf t e
  | app =>
    by_cases r : Reach P p s
    · exact (n ⟨p, ⟨f,r⟩, .inl (SortPaths.active h)⟩).elim
    · exact fun _ _ e _ => outside min h f r e
  | lam => exact (SortPaths.noLambda h).elim
  | var i =>
    by_cases r : Reach P p s
    · intro Δ σ e v args U w
      cases view h with
      | varAt l c =>
        obtain ⟨j, z⟩ := v l c ⟨f,r⟩
        cases w with
        | nil q => exact .nil q
        | cons q =>
          change Conv (σ i) _ at q
          rw [z] at q
          obtain ⟨_, u, b⟩ := q.join
          obtain ⟨_, _, rfl, _⟩ := b.pi_inv
          cases u.preserve (Q := fun z => z = var j) (by rintro _ _ rfl g; cases g; rfl) rfl
    · exact fun _ _ e _ => outside min h f r e
  | pi A E i j =>
    by_cases r : Reach P p s
    · cases view h with
      | prod d b rule eq =>
        cases sortEq eq
        exact productAt k min n ⟨f,r⟩ d b rule
          (i d (f.trans ⟨_, .dom .nil rule⟩)) (j b (f.trans ⟨_, .cod .nil rule⟩))
    · exact fun _ _ e _ => outside min h f r e

theorem opportunity (k : Tight I) (min : Bottom P (Live I) s) (live : Live I s) :
    Opportunity P s := by
  apply Classical.byContradiction
  intro n
  obtain ⟨⟨Γ,m,X⟩, ⟨h, bad⟩, T, c, d⟩ := live
  have g := transfer k min n d (Reach.refl P s)
  have e : MapTo P .ordinary Γ Γ var := by
    refine ⟨valid d, ?_⟩
    intro i L l
    rw [sub_id]
    exact (valid d).vars l
  apply bad
  exact lowerAt k g e (fun i _ _ _ _ _ => ⟨i,rfl⟩) (by rw [sub_id]; exact c) h

end FrontierResearch.RigidList
