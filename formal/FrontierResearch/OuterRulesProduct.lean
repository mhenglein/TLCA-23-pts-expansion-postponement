import FrontierResearch.OuterRules

/-! Within the second alternative the old terminal demand forces an
    actual product. It suffices to recover any typing after the root step. -/
namespace FrontierResearch.OneEntry.Outer
open Tm Regular ExtraArgument.Fixed Label SortPaths Uniqueness
open HeadCall (CanType Recover)
open Erasing (One)

variable {Γ : List Term} {A B C W X Y M T : Term} {p s t : Label}

def Main (s : Label) := s = old e ∨ s = old q

private theorem mainAx (h : P.ax s t) : Main s ↔ Main t := by
  cases h with
  | first | second => rfl
  | @keep i j v =>
    rcases i with _ | (_ | (_ | i)) <;> rcases j with _ | (_ | (_ | j)) <;>
      simp [Main, e, q, PairWitness.old, Θ, ExtraArgument.Early.fixedTable,
        PairWitness.extend, Universal.Ω] at v ⊢

private theorem mainProd (h : P.rule s t p) : Main p ↔ Old s ∧ Main t := by
  cases h with
  | @keep i j k v =>
    rcases i with _ | (_ | i) <;> rcases j with _ | (_ | (_ | j)) <;>
      rcases k with _ | (_ | (_ | k)) <;>
      simp [Old, Main, e, q, PairWitness.old, Θ, ExtraArgument.Early.fixedTable,
        PairWitness.extend, Universal.Ω] at v ⊢
  | _ => simp [Old, Main]

theorem sameMain (h : Joint P s t) : Main s ↔ Main t := by
  induction h with
  | diag => rfl
  | ax a b => exact (mainAx a).symm.trans (mainAx b)
  | prod a b d _ _ j => exact (mainProd a).trans ((and_congr (same d) j).trans (mainProd b).symm)

private theorem varType {i} (d : D P Γ (var i) X) : ∃ s, D P Γ X (sort s) := by
  generalize eq : var i = x at d
  induction d generalizing i with
  | start a => exact ⟨_, .wk a a⟩
  | @wk _ x _ _ _ _ a h _ =>
    cases x with
    | var =>
      obtain ⟨_, k⟩ := h rfl
      exact ⟨_, .wk k a⟩
    | _ => cases eq
  | conv _ _ a _ => exact ⟨_, a⟩
  | reduce bad => cases bad
  | _ => cases eq

private theorem terminal (h : P.ax (old q) s) : False := by
  cases h with | keep x => exact gate.terminal x

theorem product (d : R P Γ X (sort (old q))) : ∃ A B, X = pi A B := by
  have h := Subject.sound d
  cases X with
  | sort =>
    cases view h with
    | ax a c =>
      cases sortEq c
      cases a with
      | @keep i _ k => rcases i with _ | (_ | _) <;> cases k
  | var =>
    obtain ⟨_,k⟩ := varType h
    cases view k with | ax a _ => exact (terminal a).elim
  | pi => exact ⟨_,_,rfl⟩
  | lam => exact (noLambda h).elim
  | app =>
    obtain ⟨_,_,_,k,_⟩ := SortPaths.active h
    exact (terminal k).elim

private theorem args (h : P.rule s t (old q)) : s = old e ∧ t = old e := by
  cases h with
  | keep k =>
    obtain ⟨rfl,rfl⟩ := inputs k
    exact ⟨rfl,rfl⟩

theorem lowerE (d : R P Γ X (sort p)) (j : Main p) : R P Γ X (sort (old e)) := by
  rcases j with rfl | rfl
  · exact d
  obtain ⟨_,_,rfl⟩ := product d
  obtain ⟨_,_,f,g,k⟩ := Pair.form d
  obtain ⟨rfl,rfl⟩ := args k
  exact .prod f g (Rule.keep gate.self)

/-- The ordinary sort is used to constrain the sort recovered from the
    arbitrary R assignment. No conversion rule is used in R. -/
theorem atE (d : D P Γ X (sort (old e))) (v : R P Γ X T) :
    R P Γ X (sort (old e)) := by
  obtain ⟨_,h⟩ := ProductHead.someSort v d
  exact lowerE h ((sameMain (joint (Subject.sound h) d (.red .refl))).mpr (.inl rfl))

theorem upgrade (v : R P Γ C (sort (old q))) (d : Conv (pi A B) C)
    (h : R P Γ (pi A B) T) : R P Γ (pi A B) (sort (old q)) := by
  obtain ⟨_,_,rfl⟩ := product v
  obtain ⟨_,_,x,_,k⟩ := Pair.form v
  obtain ⟨rfl,_⟩ := args k
  obtain ⟨_,w⟩ := ProductHead.input h .refl
  have j := (sameMain (joint (Subject.sound w) (Subject.sound v) d)).mpr (.inr rfl)
  obtain ⟨_,_,f,g,l⟩ := Pair.form w
  have m := (sameMain (joint (Subject.sound f) (Subject.sound x) (piParts d).1)).mpr (.inl rfl)
  exact .prod (lowerE f m) (lowerE g ((mainProd l).mp j).2) (Rule.keep gate.other)

/-- Arbitrary reductions before the first head contraction do not give a
    different way to reach the demanded sort. -/
theorem root (v : R P Γ C (sort (old q))) (r : One C (M.inst X)) :
    Later Γ (app (lam A M) X) (old q) ↔ Recover P Γ (M.inst X) := by
  constructor
  · rintro ⟨_,l,y⟩
    obtain ⟨_,_,rfl⟩ := product y
    exact ⟨_,ProductHead.belowRoot l,_,y⟩
  · rintro ⟨_,l,_,y⟩
    obtain ⟨_,_,rfl⟩ := product v
    obtain ⟨_,_,rfl,_,_⟩ := (r.red.trans l).pi_inv
    exact ⟨_,Red.beta.trans l,upgrade v (.symm (.red (r.red.trans l))) y⟩

end FrontierResearch.OneEntry.Outer
