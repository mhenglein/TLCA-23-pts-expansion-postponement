import FrontierResearch.ExtraArgument.Fixed.Palette

namespace FrontierResearch.ExtraArgument.Fixed
open Tm Regular Uniqueness
open PairWitness (up)
open HeadCall (CanType)
open TwinStream (Head)

variable {Γ : List T} {A B X Y U V L m : T} {s t p : S}

/-- Ordinary typing of the exact subject in the question. -/
def Ordinary (Γ : List T) (U : T) := ∃ T, D Θ (U :: Γ) N T
def Answer (Γ : List T) (U : T) := CanType Θ (U :: Γ) N

private theorem witness (d : Ordinary Γ U) :
    ∃ X Y, Conv (up (up U)) (pi X Y) ∧ D Θ (Rr :: U :: Γ) (pi X Y) (sort q) ∧
      D Θ (Rr :: U :: Γ) X E := by
  obtain ⟨_, v⟩ := d
  cases view v with
  | abs b a _ =>
    cases view a with
    | prod j k l _ =>
      cases view j with
      | ax ax c =>
        cases sortEq c
        cases gate.only ax
        cases gate.force l
        obtain ⟨_,_,rfl⟩ := isProduct k
        cases view b with
        | varAt v h =>
          cases lookupEq v (.succ .zero)
          refine ⟨_,_,h,k,?_⟩
          cases view k with
          | prod x _ w t =>
            cases sortEq t
            cases (inputs w).1
            exact x

theorem reaches (d : Ordinary Γ U) : ∃ A B, Head U (pi A B) := by
  obtain ⟨_,_,h,_⟩ := witness d
  obtain ⟨_, u, v⟩ := h.join
  obtain ⟨_,_,rfl,_⟩ := v.pi_inv
  have l := (u.ren Nat.pred).ren Nat.pred
  unfold up at l
  rw [Thin.lower, Thin.lower] at l
  exact HeadFrame.readyOf (WeakHead.standard l)

theorem baseSort (u : R Θ Γ U (sort p)) (d : Ordinary Γ U) : R Θ Γ U E := by
  obtain ⟨_,_,h,v,_⟩ := witness d
  have a := Has.wk u u
  have b := Has.wk a ((valid a).sorts gate.start)
  exact alsoE u (related (Subject.sound b) v h (.inr rfl))

private theorem domainSort (u : R Θ Γ U (sort p)) (d : Ordinary Γ U)
    (red : Red U (pi A B)) (a : D Θ Γ A (sort s)) : s = e ∨ s = q := by
  obtain ⟨_,_,c,_,v⟩ := witness d
  have y := Subject.sound u
  have w := Has.wk a y
  have z := Has.wk w ((valid w).sorts gate.start)
  have l := (red.ren Nat.succ).ren Nat.succ
  exact related z v (piParts ((Conv.red l).symm.trans c)).1 (.inl rfl)

theorem asE (x : D Θ Γ X (sort s)) (h : s = e ∨ s = q) : D Θ Γ X E := by
  rcases h with rfl | rfl
  · exact x
  obtain ⟨_,_,rfl⟩ := isProduct x
  cases view x with
  | prod a b w c =>
    cases sortEq c
    obtain ⟨rfl,rfl⟩ := inputs w
    exact .prod a b gate.self

/-- There is no choice of product at the level of ordinary sorting.
    Every exposed product has both sorts, even the first one. -/
theorem ordinaryProduct (u : R Θ Γ U (sort p)) (d : Ordinary Γ U) (red : Red U (pi A B)) :
    D Θ Γ (pi A B) (sort q) := by
  have x := Subject.reduction (Subject.sound (baseSort u d)) red
  cases view x with
  | prod a b w c =>
    cases sortEq c
    have h := domainSort u d red a
    cases rightE h (.inl rfl) w
    exact .prod (asE a h) b gate.other

theorem fromProduct (u : R Θ Γ U (sort p)) (red : Red U V)
    (v : D Θ Γ V (sort q)) : Ordinary Γ U := by
  have a := Subject.sound u
  have x := Has.wk v a
  have y := Has.conv rfl (Has.start a) x (.red (red.ren Nat.succ))
  have s := (valid y).sorts gate.start
  exact ⟨_, .abs (.wk y s) (.prod s (.wk x s) gate.left)⟩

theorem ordinaryIff (u : R Θ Γ U (sort p)) :
    Ordinary Γ U ↔ ∃ A B, Head U (pi A B) ∧ D Θ Γ (pi A B) (sort q) := by
  constructor
  · intro d
    obtain ⟨_,_,h⟩ := reaches d
    exact ⟨_,_,h,ordinaryProduct u d h.red⟩
  · rintro ⟨_,_,h,v⟩
    exact fromProduct u h.red v

/-- Given the ordinary premise, any assignment of any exposed product
    suffices in the whole fixed system. -/
theorem upgrade (u : R Θ Γ U (sort p)) (d : Ordinary Γ U) (red : Red U (pi A B))
    (h : R Θ Γ (pi A B) X) : R Θ Γ (pi A B) (sort q) := by
  obtain ⟨_, v⟩ := ProductHead.input h .refl
  have j := related (Subject.sound v) (ordinaryProduct u d red) (.red .refl) (.inr rfl)
  obtain ⟨_,_,a,b,w⟩ := Pair.form v
  have s := domainSort u d red (Subject.sound a)
  cases rightE s j w
  exact .prod (alsoE a s) b gate.other

theorem criterion (u : R Θ Γ U (sort p)) (d : Ordinary Γ U) :
    Answer Γ U ↔ ∃ A B, Red U (pi A B) ∧ CanType Θ Γ (pi A B) := by
  rw [Answer, N, Early.demand gate u]
  constructor
  · rintro ⟨_, red, x⟩
    obtain ⟨_,_,rfl⟩ := isProduct (Subject.sound x)
    exact ⟨_,_,red,_,x⟩
  · rintro ⟨_,_,red,_,h⟩
    exact ⟨_,red,upgrade u d red h⟩

theorem direct (u : R Θ Γ (pi A B) (sort p)) (d : Ordinary Γ (pi A B)) :
    Answer Γ (pi A B) :=
  (criterion u d).mpr ⟨_,_,.refl,_,u⟩

end FrontierResearch.ExtraArgument.Fixed
