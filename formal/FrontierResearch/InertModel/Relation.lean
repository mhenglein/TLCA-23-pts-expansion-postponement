import FrontierResearch.InertModel.Leaf

namespace FrontierResearch.InertModel
open Tm Regular Root Spines RuleColour FamilyRoute
universe u
variable {S : Type u} {P : Spec S} {ρ τ : Nat → Nat}
  {T U A B X m n f a : Tm S} {s : S} {w r : World P}

structure Node (P : Spec S) where
  world : World P
  term : Tm S
  type : Tm S

def Mark (x : Node P) (p : S) := AtSort P x.world.src x.type p
def Legal (w : World P) (T : Tm S) :=
  (∃ p, AtSort P w.src T p) ∨ ∃ q, Conv T (sort q)

theorem legal (d : D P w.src m T) : Legal w T := by
  rcases regular d with ⟨s,rfl⟩ | ⟨s,h⟩
  · exact .inr ⟨_,.red .refl⟩
  · exact .inl ⟨_,_,.red .refl,h⟩

theorem Legal.change (h : Legal w T) (c : Conv T U) : Legal w U := by
  rcases h with ⟨s,X,e,d⟩ | ⟨s,e⟩
  · exact .inl ⟨s,X,c.symm.trans e,d⟩
  · exact .inr ⟨s,c.symm.trans e⟩

theorem Legal.move (h : Legal w T) (l : Later w r ρ τ) : Legal r (T.ren ρ) := by
  rcases h with ⟨s,d⟩ | ⟨s,e⟩
  · exact .inl ⟨s,l.rep d⟩
  · exact .inr ⟨s,convRen e ρ⟩

/-- Both a top sort and a sort with no axiom are harmless at this test.
    Every safe representative is interpreted in every extension. -/
def Basic (x : Node P) :=
  Legal x.world x.type ∧
  Handles P x.world.tgt x.term (x.type.sub (raw x.world.env)) ∧
  ∀ ⦃r ρ τ⦄, Later x.world r ρ τ → ∀ ⦃X⦄, SafeRep P r.src (x.type.ren ρ) X →
    Member P r.env r.tgt (x.term.ren τ) X

/-- At other products the argument node occurs negatively, the result
    node positively. An application with a neutral head is handled directly. -/
inductive Call : Node P → Node P → Node P → Prop
  | mk {w r : World P} {ρ τ : Nat → Nat} {m n T A B d : Tm S} {s : S} :
    Later w r ρ τ → (∀ X, ¬ SafeRep P r.src (T.ren ρ) X) →
    Conv (m.ren τ) n → ¬ Stuck n → Conv (T.ren ρ) (pi A B) →
    D P r.src (pi A B) (sort s) → D P r.src d A →
    Call ⟨w,m,T⟩ ⟨r,d.sub (raw r.env),A⟩ ⟨r,app n (d.sub (raw r.env)),B.inst d⟩

abbrev Class (P : Spec S) := Node P → Prop
def F (K J : Class P) (x : Node P) :=
  Basic x ∧ ∀ ⦃y z⦄, Call x y z → K y → J z
def Model (K : Class P) := ∀ ⦃x⦄, K x ↔ F K K x

variable {x y z : Node P} {K J : Class P}

theorem Call.step (h : Call x y z) (l : Mark x s) :
    ∃ p q, P.rule p q s ∧ Mark y p ∧ Mark z q := by
  cases h with
  | mk a _ _ _ c _ d => exact Barrier.advance (a.rep l) c d

theorem Call.sorted (h : Call x y z) (g : Basic x) : ∃ p, Mark x p := by
  rcases g.1 with u | ⟨s,q⟩
  · exact u
  cases h with
  | @mk _ _ ρ _ _ _ _ _ _ _ _ _ _ _ _ c _ _ =>
    obtain ⟨_, l, d⟩ := ((convRen q ρ).symm.trans c).join
    obtain ⟨_,_,rfl,_⟩ := d.pi_inv
    cases l.fromSort

theorem Call.notSafe (h : Call x y z) (g : Mark x s) : ¬ Safe P s := by
  intro i
  obtain ⟨_, c, d⟩ := g
  cases h with
  | mk l cold _ _ _ _ _ => exact cold _ ((show SafeRep _ _ _ _ from ⟨c,s,d,i⟩).move l)

theorem Call.notInert (h : Call x y z) (g : Mark x s) : ¬ Inert P s :=
  fun i => h.notSafe g (safeOfInert i)

theorem F.change (g : F K J ⟨w,m,T⟩) (c : Conv m n) (u : Conv T U) :
    F K J ⟨w,n,U⟩ := by
  refine ⟨⟨g.1.1.change u, changeH (changeM g.1.2.1 c) (convSub u _), ?_⟩, ?_⟩
  · intro r ρ τ l Y b
    exact (validEval Y r.sound).convert (g.1.2.2 l (b.change (convRen u.symm ρ))) (convRen c τ)
  · intro y z h d
    cases h with
    | @mk _ _ ρ τ _ _ _ _ _ _ _ l no e k t p a =>
      have s := convRen u ρ
      exact g.2 (.mk l (fun X j => no X (j.change s)) ((convRen c τ).trans e)
        k (s.trans t) p a) d

theorem F.move (g : F K J ⟨w,m,T⟩) (l : Later w r ρ τ) :
    F K J ⟨r,m.ren τ,T.ren ρ⟩ := by
  refine ⟨⟨g.1.1.move l, ?_, ?_⟩, ?_⟩
  · change Handles P _ _ ((T.ren ρ).sub (raw r.env))
    rw [l.rawEq]
    exact moveH g.1.2.1 l.act
  · intro x κ η t Y b
    have h := g.1.2.2 (l.trans t) (X := Y)
    change Member P _ _ ((m.ren τ).ren η) _
    rw [ren_ren]; exact h (by rw [ren_ren] at b; exact b)
  · intro y z h d
    cases h with
    | mk t no e k u p a =>
      simp only [ren_ren] at e no u
      exact g.2 (.mk (l.trans t) no e k u p a) d

theorem Model.move (b : Model K) (g : K ⟨w,m,T⟩) (l : Later w r ρ τ) :
    K ⟨r,m.ren τ,T.ren ρ⟩ := b.mpr ((b.mp g).move l)

theorem Model.change (b : Model K) (g : K ⟨w,m,T⟩) (c : Conv m n) (u : Conv T U) :
    K ⟨w,n,U⟩ := b.mpr ((b.mp g).change c u)

theorem Model.handles (b : Model K) (g : K ⟨w,m,T⟩) :
    Handles P w.tgt m (T.sub (raw w.env)) := (b.mp g).1.2.1

theorem Model.neutral (b : Model K) (d : Legal w T) (k : Stuck m)
    (g : Handles P w.tgt m (T.sub (raw w.env))) : K ⟨w,m,T⟩ := by
  refine b.mpr ?_
  refine ⟨⟨d,g,?_⟩,?_⟩
  · intro r ρ τ l Y h
    apply Member.neutral r.sound (moveN k τ)
    have c := convSub h.1 (raw r.env)
    rw [l.rawEq] at c
    intro _ red
    exact changeH (moveH g l.act) c red
  · intro y z h
    cases h with
    | mk _ _ c a _ _ _ => exact (a (changeN (moveN k _) c)).elim

theorem Model.atSafeRep (b : Model K) (h : SafeRep P w.src T X) :
    K ⟨w,m,T⟩ ↔ Member P w.env w.tgt m X := by
  constructor
  · intro g
    have c := (b.mp g).1.2.2 (Later.refl w) (X := X)
    simp only [renId] at c
    exact c h
  · intro g
    refine b.mpr ?_
    obtain ⟨s,d,i⟩ := h.2
    refine ⟨⟨.inl ⟨s,X,h.1,d⟩,changeH (g.handle w.sound) (convSub h.1.symm _),?_⟩,?_⟩
    · intro r ρ τ l Y k
      exact ((h.move l).agree (w := r) k).mp (l.member g)
    · intro y z u
      cases u with
      | mk l no _ _ _ _ _ => exact (no _ (h.move l)).elim

theorem Model.atCold (b : Model K) (h : Cold P w.src T X) :
    K ⟨w,m,T⟩ ↔ Member P w.env w.tgt m X :=
  b.atSafeRep h.safe

end FrontierResearch.InertModel
