import FrontierResearch.BlockedCalls.Source

namespace FrontierResearch.BlockedCalls
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

def initial : Marks := fun _ => false

/-- Only original occurrences of literal identities are tested. -/
def IdCheck (m : Tm S) :=
  ∀ μ X, Position μ X (var 0) initial m → ∀ σ, Fixed μ σ → Ready (X.sub σ) → Ready X

private theorem nodeOnFeed (h : Feed m (ident Y) n) : Node Y (var 0) m := by
  generalize e : ident Y = a at h
  induction h with
  | root => subst_vars; exact .inr (.inl ⟨rfl,rfl⟩)
  | left _ ih => exact .inl (ih e)

private theorem smaller {r t : Tm S → Tm S → Prop} (k : ∀ {x y}, r x y → t x y)
    (h : Acc t m) : Acc r m := by
  induction h with
  | intro m _ ih => exact .intro _ fun _ p => ih _ (k p)

theorem IdCheck.need (h : IdCheck m) : Acc Need m := by
  have c : Static initial (fun b => b = var 0) m := by
    rintro μ X b p ⟨σ,r,e,v⟩
    cases (fresh σ).fixed e
    exact h _ _ p _ r v
  apply smaller _ c.walk
  rintro X n ⟨_,_,_,p,g,_,_,q⟩
  exact ⟨⟨_,_,p.trans (.cons g.step q)⟩,_,_,p,nodeOnFeed g,rfl⟩

theorem IdCheck.blocked (h : IdCheck m) : Acc Blocked m := ofNeed h.need

private theorem posTyped {μ δ : Marks} (p : Position μ X b δ m) (d : D P Γ m T) :
    Typed P (lam X b) := by
  induction m generalizing Γ T δ with
  | var | sort => cases p
  | app _ _ x y =>
    cases view d with | app j k _ => exact Or.elim p (fun e => x e j) (fun e => y e k)
  | pi _ _ x y =>
    cases view d with | prod j k _ _ => exact Or.elim p (fun e => x e j) (fun e => y e k)
  | lam _ _ x y =>
    rcases p with ⟨_,rfl,rfl⟩|p
    · exact ⟨_,_,d⟩
    cases view d with
    | abs u v _ =>
      obtain ⟨_,t⟩ := domain v
      exact Or.elim p (fun e => x e t) (fun e => y e u)

private theorem projectNode (w : Report X m) :
    ∃ b, Node X b m ∧ (Uses 0 b ∨ b = var 0) := by
  induction m with
  | var | sort => cases w
  | app _ _ u v | pi _ _ u v =>
    rcases w with w|w
    · obtain ⟨_,n,z⟩ := u w; exact ⟨_,.inl n,z⟩
    obtain ⟨_,n,z⟩ := v w; exact ⟨_,.inr n,z⟩
  | lam _ _ u v =>
    rcases w with w|w|w
    · cases w with
      | direct p => exact ⟨_,.inl ⟨rfl,rfl⟩,.inl p⟩
      | wrap p =>
        have k : ∀ {b X : Tm S} {i}, Wrap i b X → Node X (var 0) b := by
          intro b X i h
          induction h with
          | here => exact .inl (.inl (.inl ⟨rfl,rfl⟩))
          | left _ ih | dom _ ih => exact .inl ih
          | right _ ih | cod _ ih => exact .inr ih
          | ann _ ih => exact .inr (.inl ih)
          | body _ ih => exact .inr (.inr ih)
        exact ⟨_,.inr (.inr (k p)),.inr rfl⟩
    · obtain ⟨_,n,z⟩ := u w; exact ⟨_,.inr (.inl n),z⟩
    obtain ⟨_,n,z⟩ := v w; exact ⟨_,.inr (.inr n),z⟩

/-- Allow arbitrary alternation of actual supplies and projections. -/
def Mix (X m : Tm S) := Need X m ∨ Project X m

private theorem checks (h : IdCheck m) (d : D P Γ m T) :
    Static initial (fun b => Uses 0 b ∨ b = var 0) m := by
  rintro μ X b p ⟨σ,r,y|e,v⟩
  · obtain ⟨_,_,t⟩ := posTyped p d
    cases view t with
    | abs g _ _ => exact readyRen (DirectDemand.required g .zero (lifted y))
  cases (fresh σ).fixed e
  exact h _ _ p _ r v

theorem IdCheck.clean (h : IdCheck m) (d : D P Γ m T) : Clean m := by
  intro X w
  obtain ⟨_,n,k⟩ := projectNode w
  apply smaller _ ((checks h d).child n k)
  rintro Y m ⟨_,_,p,q⟩
  obtain ⟨_,u,v⟩ := projectNode q
  exact ⟨⟨_,_,p⟩,_,_,p,u,v⟩

theorem IdCheck.mix (h : IdCheck m) (d : D P Γ m T) : Acc Mix m := by
  have c := checks h d
  apply smaller _ c.walk
  rintro X n (⟨_,_,_,p,g,_,_,q⟩|⟨_,_,k,w⟩)
  · exact ⟨⟨_,_,p.trans (.cons g.step q)⟩,_,_,p,nodeOnFeed g,.inr rfl⟩
  obtain ⟨_,r,v⟩ := projectNode w
  exact ⟨⟨_,_,k⟩,_,_,k,r,v⟩

theorem IdCheck.checked (h : IdCheck m) (d : D P Γ m T) : Checked m :=
  fun _ p => smaller (fun k => Or.inr k) ((h.mix d).inv (.inl p))

theorem IdCheck.project (h : IdCheck m) (d : D P Γ m T) : Acc Project m :=
  smaller (fun k => Or.inr k) (h.mix d)

/-- One initial-term test excludes the full matching relation
    and all the more general steps admitted by Via. -/
theorem IdCheck.via (h : IdCheck m) (d : D P Γ m T) : Acc Via m :=
  projected (h.project d)

/-- A witness in the original expression is also necessary at
    every stage of an infinite blocked sequence. -/
theorem identitySite (d : ¬ Acc Blocked m) :
    ∃ μ X σ, Position μ X (var 0) initial m ∧ Fixed μ σ ∧ ¬ Ready X ∧ Ready (X.sub σ) := by
  apply Classical.byContradiction
  intro h
  apply d
  apply IdCheck.blocked
  exact fun μ X p σ f r => Classical.byContradiction fun no => h ⟨μ,X,σ,p,f,no,r⟩

theorem edgeSite (g : D P Γ m T) (w : Blocked Y m) :
    ∃ μ X σ, Position μ X (var 0) initial m ∧ Fixed μ σ ∧ ¬ Ready X ∧ Ready (X.sub σ) := by
  apply Classical.byContradiction
  intro no
  have v : IdCheck m :=
    fun μ X p σ f r => Classical.byContradiction fun k => no ⟨μ,X,σ,p,f,k,r⟩
  exact (v.checked g).noBlocked _ w

def Invoked (b : Tm S) := Uses 0 b ∨ ∃ Y, Wrap 0 b Y

theorem chosen (w : Select false X m) : ∃ b, Node X b m ∧ Invoked b := by
  induction m with
  | var | sort => cases w
  | app _ _ u v | pi _ _ u v =>
    rcases w with w|w
    · obtain ⟨_,n,z⟩ := u w; exact ⟨_,.inl n,z⟩
    obtain ⟨_,n,z⟩ := v w; exact ⟨_,.inr n,z⟩
  | lam _ _ u v =>
    rcases w with ⟨rfl,y|⟨Y,z,_⟩⟩|w|w
    · exact ⟨_,.inl ⟨rfl,rfl⟩,.inl y⟩
    · exact ⟨_,.inl ⟨rfl,rfl⟩,.inr ⟨Y,z⟩⟩
    · obtain ⟨_,n,z⟩ := u w; exact ⟨_,.inr (.inl n),z⟩
    obtain ⟨_,n,z⟩ := v w; exact ⟨_,.inr (.inr n),z⟩

/-- A different necessary site, now for full selections. The
    original body has neither a direct nor a wrapped call. -/
theorem newSite (d : D P Γ m T) (h : ¬ Acc (Move false) m) :
    ∃ μ X b σ Y, Position μ X b initial m ∧ Fixed μ σ ∧ ¬ Ready X ∧ Ready (X.sub σ) ∧
      ¬ Uses 0 b ∧ (∀ Z, ¬ Wrap 0 b Z) ∧ Wrap 0 (b.sub (lift σ)) Y ∧ FromImage σ Y ∧
      Typed P (lam X b) := by
  apply Classical.byContradiction
  intro no
  apply h
  have c : Static initial Invoked m := by
    rintro μ X b p ⟨σ,f,z,r⟩
    have t := posTyped p d
    obtain ⟨_,_,a⟩ := t
    cases view a with
    | abs g _ _ =>
      have direct : Uses 0 b → Ready X :=
        fun j => readyRen (DirectDemand.required g .zero j)
      have wrapped : ∀ Z, Wrap 0 b Z → Ready X :=
        fun _ j => readyRen (j.ready g .zero).1
      rcases z with y|⟨Y,u⟩
      · exact direct (lifted y)
      rcases origin u with ⟨_,_,_,j,_⟩|k
      · exact wrapped _ j
      exact Classical.byContradiction fun bad =>
        no ⟨μ,X,b,σ,Y,p,f,bad,r,fun j => bad (direct j),fun _ j => bad (wrapped _ j),u,k.1,⟨_,_,a⟩⟩
  apply smaller _ c.walk
  rintro X n ⟨_,_,k,w⟩
  obtain ⟨_,r,v⟩ := chosen w
  exact ⟨⟨_,_,k⟩,_,_,k,r,v⟩

end FrontierResearch.BlockedCalls
