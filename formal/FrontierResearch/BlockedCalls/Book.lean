import FrontierResearch.BlockedCalls.Trace

namespace FrontierResearch.BlockedCalls
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}

/-- A finite record. At an open receiver add the first product
    of the CODOMAIN, still under the binder of the first argument. -/
inductive Book : Tm S → Prop
  | var {i : Nat} : Book (var i)
  | sort {s : S} : Book (sort s)
  | app {f a : Tm S} : Book f → Book a → Book (app f a)
  | pi {A B : Tm S} : Book A → Book B → Book (pi A B)
  | lam {L b : Tm S} : Book L → Book b →
      (∀ z, Want true L b z → ∀ A B, Head z (pi A B) → Book (pi A B)) →
      (Hit 0 b → ∀ D E, Head L (pi D E) → ∀ A B, Head E (pi A B) → Book (pi A B)) →
      Book (lam L b)

def Covered (m : Tm S) := ∃ A B, Head m (pi A B) ∧ Book (pi A B)

def Stored (σ : Nat → Tm S) := ∀ i ρ, Book ((σ i).ren ρ)

def Allowed (σ : Nat → Tm S) (m : Tm S) :=
  ∀ i Y, σ i = ident Y → Hit i m → ∀ ρ, Covered (Y.ren ρ)

private theorem Stored.up (g : Stored σ) : Stored (lift σ) := by
  rintro (_|i) ρ
  · exact .var
  rw [lift,ren_ren]
  exact g _ _

private theorem extendStored {τ} (h : Extension σ τ) (g : Stored σ) : Stored τ := by
  induction h with
  | same => exact g
  | up _ ih => exact ih g.up

private theorem Allowed.part (g : Allowed σ m) (h : ∀ {i}, Hit i n → Hit i m) :
    Allowed σ n := fun i y e u => g i y e (h u)

private theorem Allowed.under (g : Allowed σ m) (h : ∀ {i}, Hit (i+1) n → Hit i m) :
    Allowed (lift σ) n := by
  rintro (_|i) Y e u ρ
  · cases e
  change (σ i).ren Nat.succ = ident Y at e
  cases w : σ i with
  | lam L b =>
    rw [w] at e
    obtain ⟨rfl,v⟩ := Tm.lam.inj e
    have z : b = var 0 := by
      cases b with
      | var j => cases j <;> cases v; rfl
      | _ => cases v
    subst b
    rw [ren_ren]
    exact g i L w (h u) _
  | _ => rw [w] at e; cases e

private theorem notImage {ρ : Nat → Nat} (r : ∀ j, ρ j ≠ i)
    (w : Wrap i (m.ren ρ) Y) : False := by
  have up : ∀ {i} {ρ : Nat → Nat}, (∀ j, ρ j ≠ i) → ∀ j, under ρ j ≠ i+1 := by
    rintro i ρ e (_|j) eq
    · cases eq
    exact e j (Nat.succ.inj eq)
  induction m generalizing i ρ with
  | var | sort => cases w
  | app f a u v =>
    change Wrap i (app (f.ren ρ) (a.ren ρ)) Y at w
    generalize e : f.ren ρ = t at w
    cases w with
    | here =>
      cases f with
      | app _ h =>
        have q := (Tm.app.inj e).2
        cases h with
        | var j => exact r j (Tm.var.inj q)
        | _ => cases q
      | _ => cases e
    | left k => subst t; exact u r k
    | right k => exact v r k
  | lam _ _ u v =>
    cases w with
    | ann h => exact u r h
    | body h => exact v (up r) h
  | pi _ _ u v =>
    cases w with
    | dom h => exact u r h
    | cod h => exact v (up r) h

private theorem headCase (p : Protect i σ) (g : Allowed σ (app f a))
    (e : f.sub σ = app (ident Y) (var i)) :
    (∃ X, f = app (ident X) (var i) ∧ X.sub σ = Y) ∨ Covered Y := by
  cases f with
  | var j =>
    rcases p j with ⟨_,q⟩|⟨x,ρ,r,q⟩
    · rw [sub,q] at e; cases e
    rw [sub,q] at e
    cases x with
    | app _ t =>
      have d := (Tm.app.inj e).2
      cases t with
      | var k => exact (r k (Tm.var.inj d)).elim
      | _ => cases d
    | _ => cases e
  | app u v =>
    obtain ⟨h,k⟩ := Tm.app.inj e
    cases p.fixed k
    cases u with
    | var j =>
      have r := g j Y h .here id
      rw [Spines.renId] at r
      exact .inr r
    | lam L b =>
      obtain ⟨q,w⟩ := Tm.lam.inj h
      cases (fresh σ).fixed w
      exact .inl ⟨_,rfl,q⟩
    | _ => cases h
  | _ => cases e

/-- Either an old occurrence with its own substitution, or the
    requested product has already been provided at this new use. -/
private theorem recover (p : Protect i σ) (g : Allowed σ m) (w : Wrap i (m.sub σ) Y) :
    (∃ X τ, Extension σ τ ∧ Wrap i m X ∧ X.sub τ = Y ∧
       ∀ A B, Head X (pi A B) → Allowed τ (pi A B)) ∨ Covered Y := by
  induction m generalizing i σ with
  | var j =>
    rcases p j with ⟨_,e⟩|⟨t,ρ,r,e⟩
    · rw [sub,e] at w; cases w
    rw [sub,e] at w
    exact (notImage r w).elim
  | sort => cases w
  | app f a u v =>
    change Wrap i (app (f.sub σ) (a.sub σ)) Y at w
    generalize e : f.sub σ = F at w
    cases w with
    | here =>
      rcases headCase p g e with ⟨_,rfl,h⟩|r
      · exact .inl ⟨_,σ,.same,.here,h,fun _ _ t => g.part (.wrap t ·)⟩
      exact .inr r
    | left h =>
      subst F
      exact (u p (g.part (.left ·)) h).imp_left fun ⟨_,_,k,j,d,c⟩ => ⟨_,_,k,.left j,d,c⟩
    | right h =>
      exact (v p (g.part (.right ·)) h).imp_left fun ⟨_,_,k,j,d,c⟩ => ⟨_,_,k,.right j,d,c⟩
  | lam _ _ u v =>
    cases w with
    | ann h =>
      exact (u p (g.part (.ann ·)) h).imp_left fun ⟨_,_,k,j,d,c⟩ => ⟨_,_,k,.ann j,d,c⟩
    | body h =>
      exact (v p.up (g.under (.body ·)) h).imp_left fun ⟨_,_,k,j,d,c⟩ => ⟨_,_,.up k,.body j,d,c⟩
  | pi _ _ u v =>
    cases w with
    | dom h =>
      exact (u p (g.part (.dom ·)) h).imp_left fun ⟨_,_,k,j,d,c⟩ => ⟨_,_,k,.dom j,d,c⟩
    | cod h =>
      exact (v p.up (g.under (.cod ·)) h).imp_left fun ⟨_,_,k,j,d,c⟩ => ⟨_,_,.up k,.cod j,d,c⟩



/-- Transport uses the OLD typing and the old finite record. No
    induction hypothesis for a newly substituted typing is needed. -/
theorem Book.sub (b : Book m) (d : D P Γ m T) (s : Stored σ) (g : Allowed σ m) :
    Book (m.sub σ) := by
  induction b generalizing Γ T σ with
  | @var i =>
    have z := s i id
    rwa [Spines.renId] at z
  | sort => exact .sort
  | app _ _ u v =>
    cases view d with
    | app f a _ => exact .app (u f s (g.part (.left ·))) (v a s (g.part (.right ·)))
  | pi _ _ u v =>
    cases view d with
    | prod x y _ _ => exact .pi (u x s (g.part (.dom ·))) (v y s.up (g.under (.cod ·)))
  | @lam L b _ _ _ _ u v r h =>
    cases view d with
    | abs x y _ =>
      obtain ⟨_,a⟩ := domain y
      have t := g.under (.body ·)
      refine .lam (u a s (g.part (.ann ·))) (v x s.up t) ?_ ?_
      · intro z w A B k
        cases w with
        | direct call =>
          have c := lifted call
          obtain ⟨_,_,j⟩ := (Want.direct (eq := true) c).ready x
          rw [same k (mapHead j σ) rfl rfl]
          exact r L (.direct c) _ _ j (Subject.reduction a j.red) s (g.part (.direct c j ·))
        | wrap call =>
          rcases recover (fresh σ) t call with ⟨X,τ,e,q,rfl,l⟩|⟨_,_,j,o⟩
          · obtain ⟨_,_,j⟩ := (q.ready x .zero).2
            obtain ⟨_,_,p⟩ := q.typed x
            rw [same k (mapHead j τ) rfl rfl]
            exact r X (.wrap q) _ _ j (Subject.reduction p j.red) (extendStored e s.up) (l _ _ j)
          · rw [same k j rfl rfl]
            exact o
      · intro w D E k A B j
        have c := w.reflect (fresh σ) x rfl
        obtain ⟨_,_,l,_,_,p⟩ := atBinder c x
        obtain ⟨_,f⟩ := codomain (Subject.reduction a l.red)
        obtain ⟨_,e⟩ := Tm.pi.inj (same k (mapHead l σ) rfl rfl)
        rw [e] at j
        rw [same j (mapHead p (lift σ)) rfl rfl]
        exact h c _ _ l _ _ p (Subject.reduction f p.red) s.up (g.under (.follow c l p ·))

theorem Book.ren (b : Book m) (d : D P Γ m T) (ρ : Nat → Nat) : Book (m.ren ρ) := by
  rw [ren_as_sub]
  exact b.sub d (fun _ _ => .var) (fun _ _ e => by cases e)

theorem Covered.ren (c : Covered m) (d : D P Γ m T) (ρ : Nat → Nat) :
    Covered (m.ren ρ) := by
  obtain ⟨_,_,h,b⟩ := c
  exact ⟨_,_,h.ren ρ,b.ren (Subject.reduction d h.red) ρ⟩

theorem Book.report (b : Book m) {z} (w : Projection.Report z m) : Acc Projection.Project z := by
  induction b generalizing z with
  | var | sort => cases w
  | app _ _ x y | pi _ _ x y => exact Or.elim w x y
  | lam _ _ _ _ x y r _ =>
    rcases w with w|w|w
    · constructor
      rintro z' ⟨_,_,k,t⟩
      exact r _ w _ _ k t
    · exact x w
    · exact y w

theorem Covered.accessible (c : Covered m) : Acc Projection.Project m := by
  obtain ⟨_,_,h,b⟩ := c
  constructor
  rintro z ⟨_,_,p,s⟩
  rw [same p h rfl rfl] at s
  exact b.report s

end FrontierResearch.BlockedCalls
