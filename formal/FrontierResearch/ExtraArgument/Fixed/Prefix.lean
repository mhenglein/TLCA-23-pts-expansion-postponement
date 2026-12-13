import FrontierResearch.ExtraArgument.Fixed.Previous

/-! Transfer the ordinary q demand from a weakening of a sorted
    declaration back to its original position, without D strengthening. -/
namespace FrontierResearch.ExtraArgument.Fixed
open Tm Regular Uniqueness Repair
open PairWitness (up)

variable {Γ : List T} {U V A B X Y : T} {s t p : S} {i : Nat}

def Wants (Γ : List T) (A : T) := ∃ X, Conv A X ∧ D Θ Γ X (sort q)
def Supplies (Γ : List T) (A : T) := ∃ X, Red A X ∧ R Θ Γ X (sort q)
def Works (Γ : List T) (A : T) := Ordinary Γ A → Answer Γ A

theorem wants (u : R Θ Γ U (sort p)) : Wants Γ U ↔ Ordinary Γ U := by
  constructor
  · rintro ⟨_,c,d⟩
    obtain ⟨_,l,h⟩ := c.join
    exact fromProduct u l (Subject.reduction d h)
  · intro d
    obtain ⟨_,_,l,v⟩ := (ordinaryIff u).mp d
    exact ⟨_,.red l.red,v⟩

theorem lower (u : R Θ Γ U (sort p)) (a : R Θ Γ A (sort s))
    (w : Wants (A :: Γ) (up U)) : Ordinary Γ U := by
  obtain ⟨_,c,d⟩ := w
  obtain ⟨_,_,rfl⟩ := isProduct d
  obtain ⟨_,l,m⟩ := c.join
  obtain ⟨_,_,rfl,_⟩ := m.pi_inv
  have z := l.ren Nat.pred
  unfold up at z
  rw [Thin.lower] at z
  have x := Subject.sound a
  have j := related (.wk (Subject.sound u) x) d c (.inr rfl)
  have e' := Subject.reduction (Subject.sound (alsoE u j)) z
  refine fromProduct u z ?_
  cases view e' with
  | prod f b k g =>
    cases sortEq g
    cases view d with
    | prod f' _ v h =>
      cases sortEq h
      have m := (piParts ((Conv.red (z.ren Nat.succ)).symm.trans c)).1
      have g := related (.wk f x) f' m (.inl (inputs v).1)
      cases rightE g (.inl rfl) k
      exact .prod (asE f g) b gate.other

/-- Every old entry supplies exactly the requested q sort when needed. -/
structure Prior (Γ : List T) : Prop where
  ok : Valid Θ .only Γ
  entries : ∀ {i A}, Lookup Γ i A → (∃ s, R Θ Γ A (sort s)) ∧ (Wants Γ A → Supplies Γ A)

theorem Prior.more (v : Prior Γ) (a : R Θ Γ A (sort s)) (h : Works Γ A) :
    Prior (A :: Γ) := by
  refine ⟨v.ok.extend a, ?_⟩
  intro i X l
  cases l with
  | zero =>
    refine ⟨⟨_,.wk a a⟩, fun w => ?_⟩
    obtain ⟨_,d,k⟩ := (Early.demand gate a).mp (h (lower a a w))
    exact ⟨_,d.ren _,.wk k a⟩
  | succ p =>
    obtain ⟨⟨_,u⟩,h⟩ := v.entries p
    refine ⟨⟨_,.wk u a⟩, fun w => ?_⟩
    obtain ⟨_,d,k⟩ := h ((wants u).mpr (lower u a w))
    exact ⟨_,d.ren _,.wk k a⟩

private theorem output {k : S} (w : s = r ∨ s = e) (a : Θ.ax s t) (u : Θ.rule t p k) :
    p = e ∨ p = q := by
  rcases w with rfl | rfl
  · cases gate.only a; exact .inr (gate.force u)
  · have m : ∀ {b}, Θ.ax e b → b = e := by
      rintro (_|(_|(_|_))) l <;> first | rfl | cases l
    cases m a
    rcases p with _ | (_ | (_ | _)) <;> rcases k with _ | (_ | (_ | _)) <;>
      first | exact .inl rfl | exact .inr rfl | cases u
    all_goals contradiction

private theorem vacuous (s : S) : Works Γ (sort s) := by
  intro d
  obtain ⟨_,_,l⟩ := reaches d
  cases l.red.fromSort

theorem transfer (v : Prior Γ) (l : Lookup Γ i A) (c : Conv A B)
    (y : D Θ Γ B (sort p)) (h : p = e ∨ p = q) :
    ∃ X, Red A X ∧ R Θ Γ X (sort p) := by
  obtain ⟨⟨_,a⟩,z⟩ := v.entries l
  rcases h with rfl | rfl
  · exact ⟨_,.refl,alsoE a (related (Subject.sound a) y c (.inl rfl))⟩
  · exact z ⟨_,c,y⟩

theorem projection (v : Prior Γ) (w : s = r ∨ s = e) (d : D Θ Γ (lam (sort s) (var i)) X) :
    Infer Θ Γ (lam (sort s) (var i)) X := by
  cases view d with
  | abs b k t =>
    cases view k with
    | prod a y z _ =>
      cases view a with
      | ax ax eq =>
        cases sortEq eq
        have h := v.ok.sorts ax
        cases view b with
        | varAt l c =>
          obtain ⟨_,r',f⟩ := transfer (v.more h (vacuous _)) l c y (output w ax z)
          have body := Has.reduce rfl ((v.more h (vacuous _)).ok.vars l) r'
          have x := Has.abs body (Has.prod h f z)
          obtain ⟨_,l',k'⟩ := (t.symm.trans (piCod _ (c.symm.trans (.red r')))).join
          exact ⟨_,l',.reduce rfl x k'⟩

end FrontierResearch.ExtraArgument.Fixed
