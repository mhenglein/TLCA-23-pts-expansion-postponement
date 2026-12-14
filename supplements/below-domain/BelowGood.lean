import BelowCompare

namespace FrontierResearch.BelowDomain
open Tm Regular Uniqueness SortPaths DomainLists
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m n f a A B C T U V W X Y : Tm S} {p q s t i j : S} {k : Nat}
open DomainDescent (Good Cover stable fits)
open ResidualCall (Answer Fits SupplyMap supply)
variable {Ξ : List (Tm S)} {σ τ : Nat → Tm S}

/-- Exactly as many leading binders as requested, with no
    restriction on the term reached after exposing the last one. -/
inductive Row : Tm S → Nat → Prop where
  | stop {m : Tm S} : Row m 0
  | more {A m : Tm S} {k : Nat} : Row m k → Row (lam A m) (k + 1)

theorem Row.sub (g : Row m k) (σ : Nat → Tm S) : Row (m.sub σ) k := by
  induction g generalizing σ with
  | stop => exact .stop
  | more _ ih => exact .more (ih _)

theorem expose (h : Spine m k) : ∃ n, Red m n ∧ Row n k := by
  induction h with
  | base | prod => exact ⟨_, .refl, .stop⟩
  | intro _ ih =>
    obtain ⟨_, r, z⟩ := ih
    exact ⟨_, .lam .refl r, .more z⟩
  | call _ ih =>
    obtain ⟨_, r, z⟩ := ih
    cases z with
    | more w => exact ⟨_, (Red.app r .refl).trans .beta, w.sub _⟩

/-- At the next binder the subject annotation and the requested
    product domain need only be convertible. Choose a joint reduction
    where the requested input sort holds and retype the shortened row. -/
theorem Row.form (g : Row m k) (l : Layers V k) (safe : Good P m) (x : R P Γ m T)
    (h : D P Γ m V) (v : D P Γ V (sort t)) : ∃ W, Red V W ∧ R P Γ W (sort t) := by
  induction g generalizing Γ T V t with
  | stop =>
    cases l with
    | endAt =>
      cases view v with
      | ax a c =>
        cases sortEq c
        exact ⟨_, .refl, (valid x).sorts a⟩
  | @more A b k _ ih =>
    cases l with
    | @more X C _ u =>
      obtain ⟨_, _, _, _, w⟩ := Repair.generation x
      obtain ⟨_, a⟩ := domain w
      cases view h with
      | abs f _ e =>
        cases view v with
        | prod i j r c =>
          cases sortEq c
          have eq := (piParts e).1
          obtain ⟨_, y, z⟩ := eq.join
          have parts : Good P A ∧ Good P b := by cases safe with | lam _ d p => exact ⟨d, p⟩
          obtain ⟨W, d, q⟩ := cofinal parts.1 a i eq y
          obtain ⟨_, _, reduced⟩ := DomainDescent.subject safe x (.lam (y.trans d) .refl)
          obtain ⟨_, _, _, body, _⟩ := Repair.generation reduced
          have target := Subject.reduction h (.lam (y.trans d) .refl)
          have t := transport j (VisibleArgument.lowerMap i (z.trans d))
          rw [sub_id] at t
          cases view target with
          | abs body' _ e' =>
            have m := Has.conv rfl body' t (piParts e').2
            obtain ⟨_, p, ans⟩ := ih u parts.2 body m t
            exact ⟨_, .pi (z.trans d) p, .prod q ans r⟩

theorem Blocked.impossible (h : Blocked P Γ A m B C s i j t) (g : Good P m) : False := by
  obtain ⟨_, sp, _, _, alt⟩ := h.forces
  obtain ⟨_, d, r⟩ := h.body
  obtain ⟨l, v, bad⟩ := alt d r
  obtain ⟨_, e, w⟩ := expose sp
  obtain ⟨_, _, x⟩ := DomainDescent.subject g r e
  obtain ⟨_, p, ans⟩ := w.form l (g.red (stable P) e) x (Subject.reduction (Subject.sound r) e) v
  exact bad p ans

theorem Found.impossible (h : Found P Γ m) (g : Good P m) : False := by
  induction h with
  | atLam z => cases g with | lam _ _ b => exact z.impossible b
  | ann _ ih => cases g with | lam _ a _ => exact ih a
  | body _ ih => cases g with | lam _ _ b => exact ih b
  | dom _ ih => cases g with | pi a _ => exact ih a
  | cod _ ih => cases g with | pi _ b => exact ih b
  | fn _ ih => cases g with | app f _ => exact ih f

theorem good (g : Good P m) (r : R P Γ m T) (d : D P Γ m U) : Repair.Infer P Γ m U :=
  Classical.byContradiction (fun no => (locate r d no).impossible g)

theorem reduct (g : Good P m) (r : R P Γ m T) (e : Red m n) (d : D P Γ n U) :
    Repair.Infer P Γ n U := by
  obtain ⟨_, _, x⟩ := DomainDescent.subject g r e
  exact good (g.red (stable P) e) x d

theorem closed (g : Cover DomainDescent.Shut m) (r : R P Γ m T) (e : Red m n)
    (d : D P Γ n U) : Repair.Infer P Γ n U :=
  reduct (DomainDescent.closedAnnotations P g) r e d

end FrontierResearch.BelowDomain
