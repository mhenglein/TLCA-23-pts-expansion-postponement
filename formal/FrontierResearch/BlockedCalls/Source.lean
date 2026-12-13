import FrontierResearch.BlockedCalls.Control

namespace FrontierResearch.BlockedCalls
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

/-- Mark enclosing lambdas. Variables bound by a product, and the
    original free variables, can only be renamed. -/
abbrev Marks := Nat → Bool

def mark (l : Bool) (δ : Marks) : Marks
  | 0 => l
  | i+1 => δ i

def Fixed (δ : Marks) (σ : Nat → Tm S) :=
  ∀ i, δ i = false → ∃ j, σ i = var j

private def Maps (δ ε : Marks) (σ : Nat → Tm S) :=
  ∀ i, δ i = false → ∃ j, σ i = var j ∧ ε j = false

/-- Inspect the body only after lifting the SAME substitution that
    exposes the annotation. These substitutions need not be typed. -/
def Potential (δ : Marks) (q : Tm S → Prop) (X b : Tm S) :=
  ∃ σ, Fixed δ σ ∧ q (b.sub (lift σ)) ∧ Ready (X.sub σ)

/-- An occurrence in the given syntax. Do not reduce or close it. -/
def Node (X b : Tm S) : Tm S → Prop
  | var _ | sort _ => False
  | app f a | pi f a => Node X b f ∨ Node X b a
  | lam A t => (X = A ∧ b = t) ∨ Node X b A ∨ Node X b t

/-- Keep the stack of binders leading to each original occurrence. -/
def Position (μ : Marks) (X b : Tm S) (δ : Marks) : Tm S → Prop
  | var _ | sort _ => False
  | app f a => Position μ X b δ f ∨ Position μ X b δ a
  | pi A t => Position μ X b δ A ∨ Position μ X b (mark false δ) t
  | lam A t => (μ = δ ∧ X = A ∧ b = t) ∨
      Position μ X b δ A ∨ Position μ X b (mark true δ) t

def Static (δ : Marks) (q : Tm S → Prop) (m : Tm S) :=
  ∀ μ X b, Position μ X b δ m → Potential μ q X b → Ready X

/-- A move can inspect ANY prefix on a successful head path. -/
def Walk (q : Tm S → Prop) (X m : Tm S) :=
  Ready m ∧ ∃ z b, Head m z ∧ Node X b z ∧ q b

variable {q : Tm S → Prop} {δ ε : Marks}

private theorem Maps.up (g : Maps δ ε σ) (l : Bool) : Maps (mark l δ) (mark l ε) (lift σ) := by
  rintro (_|i) h
  · exact ⟨_,rfl,h⟩
  obtain ⟨_,j,k⟩ := g i h
  exact ⟨_+1,by rw [lift,j]; rfl,k⟩

private theorem collapse (f : Maps δ ε σ) (k : Potential ε q (X.sub σ) (b.sub (lift σ))) :
    Potential δ q X b := by
  obtain ⟨τ,g,v,h⟩ := k
  have p : (fun i => (lift σ i).sub (lift τ)) = lift (fun i => (σ i).sub τ) := by
    funext i
    cases i with
    | zero => rfl
    | succ n => exact sub_ren_succ (σ n) τ
  rw [sub_sub,p] at v
  rw [sub_sub] at h
  refine ⟨_,?_,v,h⟩
  intro i hi
  obtain ⟨_,j,k⟩ := f i hi
  change ∃ j, (σ i).sub τ = var j
  rw [j]
  exact g _ k

private theorem pullPrefix (r : Ready m) (p : Head (m.sub σ) n) :
    ∃ x, Head m x ∧ n = x.sub σ := by
  obtain ⟨A,B,h⟩ := r
  generalize e : pi A B = t at h
  induction h with
  | nil =>
    subst_vars
    cases p with | nil => exact ⟨_,.nil,rfl⟩ | cons k _ => cases k
  | cons k _ ih =>
    cases p with
    | nil => exact ⟨_,.nil,rfl⟩
    | cons w p =>
      obtain ⟨_,d⟩ := argument k
      cases stepUnique (d.map σ).step w
      obtain ⟨_,j,v⟩ := ih p e
      exact ⟨_,.cons k j,v⟩

/-- Store all prefixes for a potentially requested domain. -/
private inductive Archive (q : Tm S → Prop) : Marks → Tm S → Prop
  | var {δ : Marks} {i : Nat} : Archive q δ (var i)
  | sort {δ : Marks} {s : S} : Archive q δ (sort s)
  | app {δ : Marks} {f a : Tm S} : Archive q δ f → Archive q δ a → Archive q δ (app f a)
  | pi {δ : Marks} {A B : Tm S} : Archive q δ A → Archive q (mark false δ) B → Archive q δ (pi A B)
  | lam {δ : Marks} {X b : Tm S} : Archive q δ X → Archive q (mark true δ) b →
      (Potential δ q X b → Ready X) →
      (Potential δ q X b → ∀ y, Head X y → Archive q δ y) → Archive q δ (lam X b)

private def Entries (ε : Marks) (q : Tm S → Prop) (σ : Nat → Tm S) :=
  ∀ i ρ μ, (∀ j, ε j = false → μ (ρ j) = false) → Archive q μ ((σ i).ren ρ)

private theorem Entries.up (g : Entries ε q σ) (l : Bool) :
    Entries (mark l ε) q (lift σ) := by
  rintro (_|i) ρ μ t
  · exact .var
  rw [lift,ren_ren]
  exact g _ _ _ (fun j e => t (j+1) e)

private theorem Archive.sub (h : Archive q δ m) (f : Maps δ ε σ) (g : Entries ε q σ) :
    Archive q ε (m.sub σ) := by
  induction h generalizing σ ε with
  | @var _ i =>
    have p := g i id ε (fun _ e => e)
    rwa [Spines.renId] at p
  | sort => exact .sort
  | app _ _ x y => exact .app (x f g) (y f g)
  | pi _ _ x y => exact .pi (x f g) (y (f.up _) (g.up _))
  | lam _ _ r _ x y z =>
    refine .lam (x f g) (y (f.up _) (g.up _)) (fun k => readySub (r (collapse f k)) _) ?_
    intro k t p
    obtain ⟨_,h,rfl⟩ := pullPrefix (r (collapse f k)) p
    exact z (collapse f k) _ h f g

private theorem Archive.ren (h : Archive q δ m) (ρ : Nat → Nat)
    (r : ∀ i, δ i = false → ε (ρ i) = false) : Archive q ε (m.ren ρ) := by
  rw [ren_as_sub]
  exact h.sub (fun i e => ⟨_,rfl,r i e⟩) (fun _ _ _ _ => .var)

private theorem Archive.step (h : Archive q δ m) (p : WeakHead.Step m n) : Archive q δ n := by
  induction p with
  | root =>
    cases h with
    | app f a =>
      cases f with
      | lam _ v _ _ =>
        apply v.sub
        · rintro (_|i) e
          · cases e
          exact ⟨_,rfl,e⟩
        rintro (_|i) ρ μ r
        · exact a.ren ρ r
        exact .var
  | left _ ih =>
    cases h with
    | app f a => exact .app (ih f) a

private theorem Archive.head (h : Archive q δ m) (p : Head m n) : Archive q δ n := by
  induction p with
  | nil => exact h
  | cons e _ ih => exact ih (h.step e)

private theorem archive (h : Static δ q m) : Archive q δ m := by
  induction m generalizing δ with
  | var => exact .var
  | sort => exact .sort
  | app _ _ u v =>
    exact .app (u fun _ _ _ k => h _ _ _ (.inl k)) (v fun _ _ _ k => h _ _ _ (.inr k))
  | pi _ _ u v =>
    exact .pi (u fun _ _ _ k => h _ _ _ (.inl k)) (v fun _ _ _ k => h _ _ _ (.inr k))
  | lam _ _ u v =>
    have x := u fun _ _ _ k => h _ _ _ (.inr (.inl k))
    exact .lam x (v fun _ _ _ k => h _ _ _ (.inr (.inr k))) (h _ _ _ (.inl ⟨rfl,rfl,rfl⟩))
      (fun _ _ k => x.head k)

private theorem Archive.child (h : Archive q δ m) (w : Node X b m) (v : q b) :
    Acc (Walk q) X := by
  induction h generalizing X b with
  | var | sort => cases w
  | app _ _ u y | pi _ _ u y => exact Or.elim w (fun k => u k v) (fun k => y k v)
  | @lam μ _ _ _ _ _ _ x y z =>
    rcases w with ⟨rfl,rfl⟩|w|w
    · constructor
      rintro Y ⟨r,t,c,p,n,k⟩
      have g : Potential μ q X b := by
        have e : lift (Tm.var : Nat → Tm S) = Tm.var := by funext i; cases i <;> rfl
        exact ⟨Tm.var,fun i _ => ⟨i,rfl⟩,by rwa [e,sub_id],by rwa [sub_id]⟩
      exact z g t p n k
    · exact x w v
    exact y w v

theorem Static.child (h : Static δ q m) (n : Node X b m) (k : q b) : Acc (Walk q) X :=
  (archive h).child n k

/-- Raw theorem. All the checks are on original lambda occurrences.
    The instances and intervening head reducts need no extra premise. -/
theorem Static.walk (h : Static δ q m) : Acc (Walk q) m := by
  constructor
  rintro X ⟨_,_,_,p,w,c⟩
  exact ((archive h).head p).child w c

end FrontierResearch.BlockedCalls
