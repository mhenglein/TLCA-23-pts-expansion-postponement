import Unfold
import FrontierResearch.SupplyReturnCofinal

/-! Sorting after an arbitrary number of finite open unfoldings.
    Each parameter type may have its own order and arity. Only
    the individual open bodies need to have normal representatives. -/

namespace FrontierResearch.Unfold
open Tm Regular SupplyReturn
open ExtraArgument.Fixed (NF NonLam)
open LambdaInput (Cofinal)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {p q : S}
  {a b m v T U : Tm S} {i : Nat} {pick : S → Prop}

def Returns (P : Spec S) (Γ : List (Tm S)) (m : Tm S) (pick : S → Prop) :=
  ∀ ⦃V⦄, Red m V → ∃ W p, Red V W ∧ pick p ∧ R P Γ W (sort p)

theorem Returns.back (h : Returns P Γ v pick) (r : Red m v) :
    Returns P Γ m pick := by
  intro y z
  obtain ⟨_,e,d⟩ := ((Conv.red z).symm.trans (.red r)).join
  obtain ⟨_,_,a,b,c⟩ := h d
  exact ⟨_,_,e.trans a,b,c⟩

theorem anySort : Returns P Γ m (fun _ => True) ↔ Cofinal P Γ m := by
  constructor
  · intro h _ r
    obtain ⟨_,_,a,_,c⟩ := h r
    exact ⟨_,_,a,c⟩
  · intro h _ r
    obtain ⟨_,_,a,c⟩ := h r
    exact ⟨_,_,a,trivial,c⟩

/-- Use the ranked substitution of C090 on the open body itself.
    No rule for forming a product over T is required. -/
theorem Returns.insert (h : Returns P (T :: Γ) m pick)
    (x : R P Γ a T) (v : NF a) (s : R P Γ T (sort p)) (w : Simple i T) :
    Returns P Γ (m.inst a) pick := by
  obtain ⟨W,_,u,_,g⟩ := h .refl
  apply Returns.back (v := W.inst a) _ (u.sub (single a))
  intro V d
  have fixed : evolved (single a) = single a := by
    rw [evolvedOne, v.frozen (Par.id _).triangle.red]
  obtain ⟨_,z,r⟩ := cover (oneOrdinary (Subject.sound x) w (.red .refl))
    fixed (Subject.sound g) d
  obtain ⟨_,_,q,t,j⟩ := h (u.trans z)
  have y := Action.translate (action i) j (oneEnv x ⟨w,_,s⟩)
  exact ⟨_,_,r.trans (Law.reduce (law i) NormalReturn.one (single a) q),t,y.1⟩

private theorem renAdvance (k : Nat) (m : Tm S) (ρ : Nat → Nat) :
    Delay.advance k (m.ren ρ) = (Delay.advance k m).ren ρ := by
  induction k generalizing m with
  | zero => rfl
  | succ _ ih => rw [Delay.advance,Development.renames,ih,Delay.advance]

theorem Returns.weaken (h : Returns P (T :: Γ) m pick) (s : R P Γ U (sort p)) :
    Returns P (sh T :: U :: Γ) (m.ren (under Nat.succ)) pick := by
  intro v d
  obtain ⟨k,y⟩ := Parallel.count d
  have l := Delay.bound y
  rw [renAdvance] at l
  obtain ⟨_,_,q,t,j⟩ := h (Budget.later (Nat.zero_le k) m)
  exact ⟨_,_,l.trans (q.ren _),t,below j s⟩

private theorem rebind (m b : Tm S) :
    (m.ren (under Nat.succ)).inst b = m.sub (keep b) := by
  rw [inst,sub_ren]
  have e : (fun j => single b (under Nat.succ j)) = keep b := by
    funext j
    cases j <;> rfl
  rw [e]

theorem Returns.layer (h : Returns P (T :: Γ) m pick)
    (x : R P (U :: Γ) a (sh T)) (v : NF a) (d : Red b a)
    (s : R P Γ T (sort p)) (t : R P Γ U (sort q)) (w : Simple i T) :
    Returns P (U :: Γ) (m.sub (keep b)) pick := by
  rw [← rebind]
  exact ((h.weaken t).insert x v (.wk s t) (w.ren _)).back (Root.arg _ d)

abbrev layers (b : Nat → Tm S) : Supply S := fun i => keep (b i)
variable {A r B : Nat → Tm S}

/-- The rank and sort do not have to be bounded along the run. -/
structure Bodies (P : Spec S) (Γ : List (Tm S)) (A B : Nat → Tm S) : Prop where
  types : ∀ n, ∃ i p, Simple i (A n) ∧ R P Γ (A n) (sort p)
  code : ∀ n, ∃ u, Red (B n) u ∧ NF u ∧ R P (A (n+1) :: Γ) u (sh (A n))

theorem Bodies.finiteReturns (g : Bodies P Γ A B) (h : Returns P (A 0 :: Γ) m pick)
    (n : Nat) : Returns P (A n :: Γ) (finite (layers B) m n) pick := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨_,_,w,s⟩ := g.types n
    obtain ⟨_,_,_,t⟩ := g.types (n+1)
    obtain ⟨_,d,v,x⟩ := g.code n
    exact ih.layer x v d s t w

structure Steps (r B : Nat → Tm S) : Prop where
  path : ∀ n, Red (dev (r n)) ((B n).inst (r (n+1)))
  visible : ∀ n {X y}, r n = lam X y → ∃ U u, B n = lam U u

theorem Steps.system (g : Steps r B) : System (actual r) (layers B) := by
  intro i
  constructor
  · rintro (_|j)
    · exact g.path i
    · exact .refl
  · rintro (_|j) _ _ e
    · exact g.visible i e
    · cases e

/-- Even the actual parameters only need to reach their prescribed types
    at unboundedly many indices. They need not have normal forms. -/
theorem Returns.recursive (h : Returns P (A 0 :: Γ) m pick) (g : Bodies P Γ A B)
    (p : Steps r B) (y : ∀ k, ∃ n u, k ≤ n ∧ Red (r n) u ∧ R P Γ u (A n)) :
    Returns P Γ (m.inst (r 0)) pick := by
  intro v d
  obtain ⟨k,t⟩ := Parallel.count d
  obtain ⟨n,u,l,q,j⟩ := y k
  have a := p.system.factor (m := m) t l
  obtain ⟨w,_,e,b,c⟩ := g.finiteReturns h n (Budget.later (Nat.zero_le k) _)
  exact ⟨_,_,a.trans ((e.sub _).trans (Root.arg w q)),b,instantiate c j⟩

theorem recursiveCofinal (h : Cofinal P (A 0 :: Γ) m) (g : Bodies P Γ A B)
    (p : Steps r B) (y : ∀ k, ∃ n u, k ≤ n ∧ Red (r n) u ∧ R P Γ u (A n)) :
    Cofinal P Γ (m.inst (r 0)) :=
  anySort.mp ((anySort.mpr h).recursive g p y)

theorem recursiveAt (h : ∀ ⦃v⦄, Red m v → ∃ w, Red v w ∧ R P (A 0 :: Γ) w (sort q))
    (g : Bodies P Γ A B) (p : Steps r B)
    (y : ∀ k, ∃ n u, k ≤ n ∧ Red (r n) u ∧ R P Γ u (A n)) :
    ∀ ⦃v⦄, Red (m.inst (r 0)) v → ∃ w, Red v w ∧ R P Γ w (sort q) := by
  have z : Returns P (A 0 :: Γ) m (· = q) := by
    intro v d
    obtain ⟨_,l,c⟩ := h d
    exact ⟨_,_,l,rfl,c⟩
  intro v d
  obtain ⟨_,_,l,rfl,c⟩ := z.recursive g p y d
  exact ⟨_,l,c⟩

end FrontierResearch.Unfold
