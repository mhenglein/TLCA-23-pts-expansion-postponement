import DomainPeak

namespace FrontierResearch.DomainLists
open Tm Regular Uniqueness SortPaths SortRecovery
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m a A B C X Y T U V : Tm S} {p q r s t i j : S} {xs ys : List S}


/-- A literal sort in one derivation forces the other assigned type to
    reduce to a sort, though it can have a different label. -/
theorem ordinaryEnd (x : R P Γ m (sort p)) (y : D P Γ m T) : ∃ q, Red T (sort q) := by
  have c := unique Reflection.oneSort.1 (Collapse.typing y) (Collapse.typing (Subject.sound x))
  obtain ⟨_, l, r⟩ := c.join
  rw [Red.fromSort (s := ()) r] at l
  obtain ⟨U, k, e⟩ := Collapse.pull l (m := T) rfl
  cases U with
  | sort => exact ⟨_, k⟩
  | _ => cases e

def Gap (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  ∃ p q, R P Γ m (sort p) ∧ D P Γ m (sort q) ∧ ¬ R P Γ m (sort q)

theorem Gap.spine (h : Gap P Γ m) : Spine m 0 := by
  obtain ⟨p, q, x, y, n⟩ := h
  obtain ⟨k, z⟩ := split x y (fun c => n ((sortEq c) ▸ x))
  have e := (z.layers x).eq .endAt
  cases e
  exact z

theorem move (no : ¬ Gap P Γ m) (x : R P Γ m (sort p)) (y : D P Γ m (sort q)) :
    R P Γ m (sort q) := Classical.byContradiction (fun n => no ⟨_, _, x, y, n⟩)

theorem productGap (z : Gap P Γ (pi A B)) : Gap P Γ A ∨ Gap P (A :: Γ) B := by
  obtain ⟨_, _, x, y, n⟩ := z
  obtain ⟨_, _, f, g, _⟩ := Pair.form x
  cases view y with
  | prod a b r e =>
    cases sortEq e
    apply Classical.byContradiction
    intro no
    exact n (.prod (move (fun t => no (.inl t)) f a) (move (fun t => no (.inr t)) g b) r)

/-- A sole argument to a written lambda cannot create a gap at
    the result sort. Its annotation or its body already has one. -/
theorem singleGap (z : Gap P Γ (app (lam A m) a)) : Gap P Γ A ∨ Gap P (A :: Γ) m := by
  have b : Spine m 0 := by cases z.spine with | call h => cases h with | intro b => exact b
  obtain ⟨_, _, x, y, n⟩ := z
  obtain ⟨_, _, f, u, _⟩ := Pair.appInv x
  obtain ⟨_, _, l, g, w⟩ := Repair.generation f
  obtain ⟨_, _, uEq, k, _⟩ := l.pi_inv
  cases uEq
  obtain ⟨_, _, i, _⟩ := Pair.form w
  cases b.layers g with
  | endAt =>
    cases view y with
    | app d _ e =>
      cases view d with
      | abs t v c =>
        obtain ⟨q, j⟩ := ordinaryEnd g t
        have eq := (convSub ((Conv.red j).symm.trans (piParts c).2) (single a)).trans e
        change Conv (sort q) _ at eq
        cases sortEq eq
        cases view v with
        | prod h o r _ =>
          have s := Subject.reduction o j
          have target := Has.conv rfl t s (.red j)
          cases view s with
          | ax axiom' c' =>
            cases sortEq c'
            apply Classical.byContradiction
            intro no
            have u' := move (fun t => no (.inl t)) i h
            have b' := move (fun t => no (.inr t)) g target
            have F := Has.abs b' (.prod u' ((valid b').sorts axiom') r)
            exact n (.app (B := sort _) (.reduce rfl F (.pi k .refl)) u)

/-- Starting at a gap, the descent uses only the two sides of
    products and the binder or body of an immediate beta redex. -/
inductive Hit (P : Spec S) : List (Tm S) → Tm S → Prop where
  | two {Γ : List (Tm S)} {f a b : Tm S} :
      Spine f 2 → Gap P Γ (app (app f a) b) → Hit P Γ (app (app f a) b)
  | ann {Γ : List (Tm S)} {A m a : Tm S} : Hit P Γ A → Hit P Γ (app (lam A m) a)
  | body {Γ : List (Tm S)} {A m a : Tm S} : Hit P (A :: Γ) m → Hit P Γ (app (lam A m) a)
  | dom {Γ : List (Tm S)} {A B : Tm S} : Hit P Γ A → Hit P Γ (pi A B)
  | cod {Γ : List (Tm S)} {A B : Tm S} : Hit P (A :: Γ) B → Hit P Γ (pi A B)

theorem Gap.hit (g : Gap P Γ m) : Hit P Γ m := by
  induction m using (sizeOfWFRel (α := Tm S)).wf.induction generalizing Γ with
  | h m ih =>
    cases m with
    | sort =>
      obtain ⟨_, _, x, y, n⟩ := g
      cases view y with
      | ax a c => cases sortEq c; exact (n ((valid x).sorts a)).elim
    | var | lam => cases g.spine
    | pi A B =>
      rcases productGap g with h | h
      · exact .dom (ih A (by change sizeOf A < sizeOf (pi A B); simp <;> omega) h)
      · exact .cod (ih B (by change sizeOf B < sizeOf (pi A B); simp <;> omega) h)
    | app f a =>
      cases g.spine with
      | call d =>
        cases d with
        | call b => exact .two b g
        | @intro A m _ b =>
          rcases singleGap g with h | h
          · exact .ann (ih A (by change sizeOf A < sizeOf (app (lam A m) a); simp <;> omega) h)
          · exact .body (ih m (by change sizeOf m < sizeOf (app (lam A m) a); simp <;> omega) h)

def DoubleTest (P : Spec S) :=
  ∀ ⦃Γ f a b⦄, Spine f 2 → ¬ Gap P Γ (app (app f a) b)

theorem Hit.fails (z : Hit P Γ m) (ok : DoubleTest P) : False := by
  induction z with
  | two sp g => exact ok sp g
  | ann _ ih | body _ ih | dom _ ih | cod _ ih => exact ih

theorem doubleCriterion (P : Spec S) :
    (∀ ⦃Γ m p q⦄, R P Γ m (sort p) → D P Γ m (sort q) → R P Γ m (sort q)) ↔ DoubleTest P := by
  constructor
  · rintro h _ _ _ _ _ ⟨_, _, x, y, n⟩
    exact n (h x y)
  · intro h Γ m p q x y
    exact move (fun z => z.hit.fails h) x y

end FrontierResearch.DomainLists
