import FrontierResearch.ExtraArgument.Fixed.Restore

namespace FrontierResearch.ExtraArgument.Fixed
open Tm Regular Repair
open PairWitness (nodes)
open BareResult (Bare)

universe u
section
variable {I : Type u} {P : Spec I} {Γ : List (Tm I)} {m X A B : Tm I} {s : I}

def Fits (m : Tm I) := ∃ X, Red m X ∧ NF X ∧ Check X

theorem prepare (v : Valid P .only Γ) (h : ∀ A ∈ Γ, Fits A) : Prepared P Γ := by
  induction Γ with
  | nil => exact ⟨v, by intro _ _ g; cases g⟩
  | cons A Γ ih =>
    obtain ⟨_, a⟩ := ProductHead.previous (v.vars .zero)
    obtain ⟨_, l, n, k⟩ := h A (.head _)
    have t := ih (valid a) (fun _ z => h _ (.tail _ z))
    exact t.push a l n (exactSort (restore n k t (Subject.reduction (Subject.sound a) l)))

theorem lastArgTyped (v : Valid P .only Γ) (h : ∀ A ∈ Γ, Fits A) {r : I}
    (d : D P Γ (Early.lastArg r) X) : Infer P Γ (Early.lastArg r) X :=
  restore (.lam .sort .var) (by simp [Early.lastArg, Check, Spine]) (prepare v h) d

private theorem pos (m : Tm I) : 0 < nodes m := by
  cases m <;> simp only [nodes] <;> repeat first | exact Nat.zero_lt_one | apply Nat.add_pos_left

theorem leaf (h : nodes m < 3) : Bare m := by
  cases m with
  | var => exact .var
  | sort => exact .sort
  | app x y | pi x y | lam x y =>
    exact False.elim ((Nat.not_le_of_lt h) (Nat.add_le_add (Nat.add_le_add_left (pos x) 1) (pos y)))

theorem splitNodes {n : Nat} (h : 1 + nodes A + nodes B < n+2) :
    nodes A < n ∧ nodes B < n := by
  constructor
  · exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (by
      rw [← Nat.one_add (nodes A)]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (pos B) _) h))
  · exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (by
      change nodes B + 2 < n + 2
      rw [Nat.add_comm (nodes B) 2]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (pos A) 1) _) h))

private theorem bareSmall (d : D P Γ m (sort s)) (h : nodes m < 5) : Bare m := by
  cases m with
  | var => exact .var
  | sort => exact .sort
  | lam => exact (SortPaths.noLambda d).elim
  | pi a b =>
    have k := splitNodes (A := a) (B := b) (n := 3) h
    exact .prod (leaf k.1) (leaf k.2)
  | app a b =>
    have k := splitNodes (A := a) (B := b) (n := 3) h
    exact .app (leaf k.1) (leaf k.2)

theorem smallProduct (d : D P Γ (pi A B) (sort s)) (h : nodes (pi A B) < 7) :
    Bare (pi A B) := by
  obtain ⟨_, x⟩ := domain d
  obtain ⟨_, y⟩ := codomain d
  have k := splitNodes (A := A) (B := B) (n := 5) h
  exact .prod (bareSmall x k.1) (bareSmall y k.2)

private theorem shortSpine (h : nodes m < 5) : Spine m := by
  cases m with
  | app a b =>
    have k := splitNodes (A := a) (B := b) (n := 3) h
    have y := leaf k.2
    rw [Spine]
    constructor
    · cases a with
      | app a b =>
        have z := splitNodes (A := a) (B := b) (n := 1) k.1
        exact False.elim ((Nat.not_le_of_lt z.1) (pos a))
      | _ => trivial
    · intro _ _ eq; cases eq; cases y
  | _ => trivial

private theorem smallCheck (h : nodes m < 7) : Check m := by
  induction m with
  | sort | var => trivial
  | lam a b i j =>
    have k := splitNodes (A := a) (B := b) (n := 5) h
    exact ⟨i (Nat.lt_trans k.1 (by decide)), j (Nat.lt_trans k.2 (by decide)), shortSpine k.2⟩
  | pi a b i j | app a b i j =>
    have k := splitNodes (A := a) (B := b) (n := 5) h
    exact ⟨i (Nat.lt_trans k.1 (by decide)), j (Nat.lt_trans k.2 (by decide))⟩

theorem smallSorted (d : D P Γ m (sort s)) (h : nodes m < 9) : Check m := by
  cases m with
  | sort | var => trivial
  | lam => exact (SortPaths.noLambda d).elim
  | pi a b | app a b =>
    have k := splitNodes (A := a) (B := b) (n := 7) h
    exact ⟨smallCheck k.1, smallCheck k.2⟩

theorem prepareSmall (v : Valid P .only Γ)
    (h : ∀ A ∈ Γ, ∃ X, Red A X ∧ NF X ∧ nodes X < 9) : Prepared P Γ := by
  induction Γ with
  | nil => exact ⟨v, by intro _ _ g; cases g⟩
  | cons A Γ ih =>
    obtain ⟨_, a⟩ := ProductHead.previous (v.vars .zero)
    obtain ⟨_, l, n, size⟩ := h A (.head _)
    have t := ih (valid a) (fun _ z => h _ (.tail _ z))
    have d := Subject.reduction (Subject.sound a) l
    exact t.push a l n (exactSort (restore n (smallSorted d size) t d))

theorem checkProduct (d : D P Γ (pi A B) (sort s)) (h : nodes (pi A B) < 11) :
    Check (pi A B) := by
  obtain ⟨_, x⟩ := domain d
  obtain ⟨_, y⟩ := codomain d
  have k := splitNodes (A := A) (B := B) (n := 9) h
  exact ⟨smallSorted x k.1, smallSorted y k.2⟩
end

variable {Γ : List T} {U A B : T} {p : S}

/-- Below seven, with no restrictions at all on the earlier entries or
    the length and positions of contractions to the chosen product. -/
theorem belowSeven (u : R Θ Γ U (sort p)) (d : Ordinary Γ U)
    (l : Red U (pi A B)) (h : nodes (pi A B) < 7) : Answer Γ U := by
  have v := ordinaryProduct u d l
  exact (criterion u d).mpr ⟨_,_,l,_,(smallProduct v h).restore (valid u) v⟩

theorem normalCase (u : R Θ Γ U (sort p)) (d : Ordinary Γ U)
    (g : Prepared Θ Γ) (l : Red U (pi A B)) (n : NF (pi A B)) (h : Check (pi A B)) :
    Answer Γ U := by
  have v := ordinaryProduct u d l
  exact (criterion u d).mpr ⟨_,_,l,_,exactSort (restore n h g v)⟩

theorem belowEleven (u : R Θ Γ U (sort p)) (d : Ordinary Γ U)
    (g : ∀ A ∈ Γ, ∃ X, Red A X ∧ NF X ∧ nodes X < 9)
    (l : Red U (pi A B)) (n : NF (pi A B)) (h : nodes (pi A B) < 11) :
    Answer Γ U :=
  normalCase u d (prepareSmall (valid u) g) l n (checkProduct (ordinaryProduct u d l) h)

end FrontierResearch.ExtraArgument.Fixed
