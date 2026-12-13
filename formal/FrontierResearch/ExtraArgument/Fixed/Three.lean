import FrontierResearch.ExtraArgument.Fixed.Bodies

/-! Keep r and q. Collapse every old sort to e. This is a homomorphism
    of Θ, even for tagged old tables with multiple outputs. -/
namespace FrontierResearch.ExtraArgument.Fixed
open Tm Regular Uniqueness Repair Guard
open PairWitness (nodes)
open BareResult (Bare)
open HeadCall (CanType)

def collapse : S → S
  | none => r
  | some none => q
  | some (some _) => e

abbrev erase := changeSort collapse
def Three (Γ : List T) := Γ.map erase = Γ

variable {Γ : List T} {m U A B X : T} {p s t : S} {k : Mode}

private theorem ax (a : Θ.ax p s) : Θ.ax (collapse p) (collapse s) := by
  rcases p with _|(_|_) <;> rcases s with _|(_|_) <;>
    first | exact gate.base | exact gate.start | cases a

private theorem rule (a : Θ.rule p s t) : Θ.rule (collapse p) (collapse s) (collapse t) := by
  rcases p with _|(_|_) <;> rcases s with _|(_|_) <;> rcases t with _|(_|_) <;>
    first | exact gate.self | exact gate.other | exact gate.left | exact gate.right | cases a

private theorem second (a : Θ.rule p s t) : collapse s = e ∨ collapse s = q := by
  rcases s with _|(_|_)
  · rcases p with _|(_|_) <;> rcases t with _|(_|_) <;> cases a
  · exact .inr rfl
  · exact .inl rfl

theorem eraseTyping (d : Has Θ k Γ m X) :
    Has Θ k (Γ.map erase) (erase m) (erase X) :=
  FiniteTable.translate collapse ax rule d

/-- Recursion on the subject of an arbitrary ordinary typing.
    Its translated derivation only needs e and q in the second
    premise of a product. No restrictions on the assigned type X. -/
theorem inferThree (v : Prior (Γ.map erase)) (h : Shape (erase m)) (d : D Θ Γ m X) :
    Infer Θ (Γ.map erase) (erase m) (erase X) := by
  induction m generalizing Γ X with
  | var => exact Bare.var.infer v.ok (eraseTyping d)
  | sort => exact Bare.sort.infer v.ok (eraseTyping d)
  | app f a i j =>
    cases view d with
    | app x y c =>
      have b := converts collapse c
      rw [instanceEq] at b
      exact applyAny (i v h.1 x) (j v h.2 y) b
  | pi A B i j =>
    cases view d with
    | prod x y w c =>
      rename_i _ bSort _
      have a := exactSort (i v h.1 x)
      have b : Infer Θ (erase A :: Γ.map erase) (erase B) (sort (collapse bSort)) := by
        rcases h.2 with l|⟨k,g⟩
        · exact l.infer (v.ok.extend a) (eraseTyping y)
        · exact j (Γ := A :: Γ) (v.more a (stable a k)) g y
      exact ⟨_,NF.sort.down (converts collapse c).symm,.prod a (exactSort b) (rule w)⟩
  | lam A m i j =>
    cases view d with
    | abs y p c =>
      cases view p with
      | prod x z w _ =>
        have a := exactSort (i v h.1 x)
        have g := v.more a (stable a h.2.1)
        have b := j (Γ := A :: Γ) g h.2.2.1 y
        obtain ⟨_,u,l,t⟩ := body g h.2.2.2 (eraseTyping y) b (eraseTyping z) (second w)
        have s := Has.abs l (Has.prod a t (rule w))
        obtain ⟨_,d',k⟩ := ((converts collapse c).symm.trans (piCod (erase A) u)).join
        exact ⟨_,d',.reduce rfl s k⟩

theorem eraseSize (m : T) : nodes (erase m) = nodes m := by
  induction m <;> simp_all [erase, changeSort, nodes]

theorem solveThree (v : Prior Γ) (t : Three Γ) (x : erase U = U)
    (u : R Θ Γ U (sort p)) (l : Red U (pi A B)) (z : Shape (erase (pi A B))) :
    Works Γ U := by
  intro d
  have b : Prior (Γ.map erase) := t.symm ▸ v
  have a := exactSort (inferThree b z (ordinaryProduct u d l))
  have m : Red (erase U) (erase (pi A B)) := reduces collapse l
  rw [x] at m
  rw [show Γ.map erase = Γ from t] at a
  exact (Early.demand gate u).mpr ⟨_,m,a⟩

theorem eraseNF (n : NF m) : NF (erase m) := by
  induction n with
  | var => exact .var
  | sort => exact .sort
  | pi _ _ i j => exact .pi i j
  | lam _ _ i j => exact .lam i j
  | @app f a _ _ k i j =>
    refine .app i j ?_
    cases f with
    | lam => exact (k rfl).elim
    | _ => intro _ _ g; cases g

theorem eraseBodies (h : Bodies m) : Bodies (erase m) := by
  induction m with
  | var | sort => trivial
  | pi _ _ i j | app _ _ i j => exact ⟨i h.1,j h.2⟩
  | lam A b i j =>
    refine ⟨i h.1,j h.2.1,?_⟩
    have k : NonApp b := h.2.2
    cases b with
    | app => exact (k rfl).elim
    | _ => intro _ _ g; cases g

theorem threeIff : Three Γ ↔ ∀ m ∈ Γ, erase m = m := by
  induction Γ with
  | nil => simp [Three]
  | cons A Γ i => simp [Three, show Γ.map erase = Γ ↔ _ from i]

/-- All quantifiers are over Θ. Only the syntax of the input context
    is restricted to the three distinguished sorts. -/
theorem firstThree (t : Three Γ) (v : Valid Θ .only Γ) (d : D Θ Γ N X)
    (bad : ¬ CanType Θ Γ N) :
    ∃ Δ U Ξ, Γ = Ξ ++ U :: Δ ∧ Prior Δ ∧ R Θ Δ U E ∧ Ordinary Δ U ∧ ¬ Answer Δ U ∧
      (∃ f a, U = app f a) ∧ (∃ A B, Red U (pi A B)) ∧
      ∀ A B, Red U (pi A B) → D Θ Δ (pi A B) (sort q) ∧ ¬ CanType Θ Δ (pi A B) ∧
        9 ≤ nodes (pi A B) ∧ ¬ Shape (erase (pi A B)) ∧ (NF (pi A B) → ¬ Bodies (pi A B)) := by
  obtain ⟨Δ,U,Ξ,eq,g,u,o,b,j,l,r'⟩ := firstFailure v (fun p => bad (p.answer d))
  refine ⟨Δ,U,Ξ,eq,g,u,o,b,j,l,?_⟩
  subst Γ
  have p := threeIff.mp t
  have y : Three Δ := threeIff.mpr (fun m h => p m (List.mem_append_right _ (.tail _ h)))
  have x := p U (List.mem_append_right _ (.head _))
  intro A B h
  obtain ⟨a,k,_⟩ := r' A B h
  have no := fun z => b (solveThree g y x u h z o)
  refine ⟨a,k,?_,no,fun n z => no (shape (eraseNF n) (eraseBodies z))⟩
  apply Nat.le_of_not_lt
  intro less
  have w := eraseSize (pi A B)
  exact no (smallShape (eraseTyping a) (by change nodes (erase (pi A B)) < 9; rwa [w]))

theorem threeContext (t : Three Γ) (v : Valid Θ .only Γ) (d : D Θ Γ N X)
    (test : ∀ U ∈ Γ, (∃ A B, Red U (pi A B)) →
      ∃ A B, Red U (pi A B) ∧ (nodes (pi A B) < 9 ∨ (NF (pi A B) ∧ Bodies (pi A B)))) :
    CanType Θ Γ N := by
  refine Classical.byContradiction fun bad => ?_
  obtain ⟨_,U,_,eq,_,_,_,_,_,l,r'⟩ := firstThree t v d bad
  subst Γ
  obtain ⟨A,B,h,z|⟨n,f⟩⟩ := test U (List.mem_append_right _ (.head _)) l
  · exact Nat.not_lt_of_le (r' A B h).2.2.1 z
  · exact (r' A B h).2.2.2.2 n f

end FrontierResearch.ExtraArgument.Fixed
