import FrontierResearch.BlockedCalls.LossChain.Approximation

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

def Shut (m : Tm S) := ∀ σ, m.sub σ = m

/-- Selective expansion. Each added term is a closed application
    whose own syntax already has a record. -/
inductive Later : Tm S → Tm S → Prop
  | hide {f a t g b : Tm S} : Shut (app f a) → Book (app f a) → Head (app f a) t →
      Later t (app g b) → Later (app f a) (app g b)
  | var {i : Nat} : Later (var i) (var i)
  | sort {s : S} : Later (sort s) (sort s)
  | app {f a g b : Tm S} : Later f g → Later a b → Later (app f a) (app g b)
  | lam {L b X y : Tm S} : Later L X → Later b y → Later (lam L b) (lam X y)
  | pi {L b X y : Tm S} : Later L X → Later b y → Later (pi L b) (pi X y)

theorem Later.refl (m : Tm S) : Later m m := by
  induction m with
  | var => exact .var
  | sort => exact .sort
  | app _ _ u v => exact .app u v
  | lam _ _ u v => exact .lam u v
  | pi _ _ u v => exact .pi u v

theorem Shut.renames (h : Shut m) (ρ : Nat → Nat) : m.ren ρ = m := by
  rw [ren_as_sub,h _]

private theorem renameLater (p : Later m n) (ρ : Nat → Nat) :
    Later (m.ren ρ) (n.ren ρ) := by
  induction p generalizing ρ with
  | hide h k d _ u =>
    rw [h.renames]
    have w := d.ren ρ
    rw [h.renames] at w
    exact .hide h k w (u ρ)
  | var => exact .var
  | sort => exact .sort
  | app _ _ u v => exact .app (u _) (v _)
  | lam _ _ u v => exact .lam (u _) (v _)
  | pi _ _ u v => exact .pi (u _) (v _)

variable {τ : Nat → Tm S}

private theorem upLater (x : ∀ i, Later (σ i) (τ i)) :
    ∀ i, Later (lift σ i) (lift τ i) := by
  rintro (_|i)
  · exact .var
  exact renameLater (x i) _

theorem Later.sub (p : Later m n) (x : ∀ i, Later (σ i) (τ i)) :
    Later (m.sub σ) (n.sub τ) := by
  induction p generalizing σ τ with
  | hide h k d _ u =>
    rw [h σ]
    have w := mapHead d σ
    rw [h σ] at w
    exact .hide h k w (u x)
  | var => exact x _
  | sort => exact .sort
  | app _ _ u v => exact .app (u x) (v x)
  | lam _ _ u v => exact .lam (u x) (v (upLater x))
  | pi _ _ u v => exact .pi (u x) (v (upLater x))

theorem Later.inst (p : Later m n) (q : Later X Y) : Later (m.inst X) (n.inst Y) := by
  apply p.sub (σ := single X) (τ := single Y)
  rintro (_|i)
  · exact q
  exact .var

private theorem step (p : Later m n) (h : WeakHead.Step n X) :
    ∃ t, Head m t ∧ Later t X := by
  induction p generalizing X with
  | hide _ _ d _ u =>
    obtain ⟨_,r,w⟩ := u h
    exact ⟨_,d.trans r,w⟩
  | var | sort | pi | lam => cases h
  | app f a u _ =>
    cases h with
    | root =>
      cases f with
      | lam _ b => exact ⟨_,.cons .root .nil,b.inst a⟩
    | left j =>
      obtain ⟨_,r,w⟩ := u j
      exact ⟨_,r.left _,.app w a⟩

theorem Later.head (p : Later m n) (h : Head n X) : ∃ t, Head m t ∧ Later t X := by
  induction h generalizing m with
  | nil => exact ⟨_,.nil,p⟩
  | cons h _ ih =>
    obtain ⟨_,r,w⟩ := step p h
    obtain ⟨_,j,q⟩ := ih w
    exact ⟨_,r.trans j,q⟩

theorem Shut.noUse (c : Shut m) (h : Uses i m) : False := by
  rw [← c.renames (fun _ => i+1)] at h
  obtain ⟨_,p,_⟩ := fromRen h
  exact Nat.succ_ne_self _ p

theorem Shut.noWrap (c : Shut m) (h : Wrap i m Y) : False := by
  rw [← c.renames (fun _ => i+1)] at h
  exact outsideWrap (fun _ => Nat.succ_ne_self i) h

theorem Shut.noHit (c : Shut m) (h : Hit i m) : False := by
  let σ := fun _ : Nat => m
  have g : Protect i σ := fun _ => .inr ⟨m,fun _ => i+1,fun _ => Nat.succ_ne_self i,
    (c.renames _).symm⟩
  exact g.free 0 h.may

theorem Shut.notVarArg (c : Shut (app f (var j))) : False := by
  have k := c.renames Nat.succ
  exact Nat.succ_ne_self _ (Tm.var.inj (Tm.app.inj k).2)

theorem Later.uses (k : Later m n) (h : Uses i m) : Uses i n := by
  induction k generalizing i with
  | hide g _ _ _ _ => exact (g.noUse h).elim
  | var | sort => cases h
  | app c _ u v =>
    rcases h with rfl|t|t
    · cases c; exact .inl rfl
    · exact .inr (.inl (u t))
    exact .inr (.inr (v t))
  | pi _ _ u v | lam _ _ u v => exact Or.imp u v h

theorem Later.wrap (k : Later m n) (h : Wrap i m Y) : ∃ q, Wrap i n q ∧ Later Y q := by
  induction h generalizing n with
  | here =>
    cases k with
    | hide g _ _ _ => exact (g.noWrap .here).elim
    | app f _ =>
      cases f with
      | hide g _ _ _ => exact g.notVarArg.elim
      | app x y =>
        cases y
        cases x with
        | lam a b => cases b; exact ⟨_,.here,a⟩
  | left h ih =>
    cases k with
    | hide g _ _ _ => exact (g.noWrap (.left h)).elim
    | app f _ => obtain ⟨_,t,w⟩ := ih f; exact ⟨_,.left t,w⟩
  | right h ih =>
    cases k with
    | hide g _ _ _ => exact (g.noWrap (.right h)).elim
    | app _ a => obtain ⟨_,t,w⟩ := ih a; exact ⟨_,.right t,w⟩
  | dom _ ih => cases k with | pi f _ => obtain ⟨_,t,w⟩ := ih f; exact ⟨_,.dom t,w⟩
  | cod _ ih => cases k with | pi _ a => obtain ⟨_,t,w⟩ := ih a; exact ⟨_,.cod t,w⟩
  | ann _ ih => cases k with | lam f _ => obtain ⟨_,t,w⟩ := ih f; exact ⟨_,.ann t,w⟩
  | body _ ih => cases k with | lam _ a => obtain ⟨_,t,w⟩ := ih a; exact ⟨_,.body t,w⟩

end FrontierResearch.BlockedCalls.LossChain
