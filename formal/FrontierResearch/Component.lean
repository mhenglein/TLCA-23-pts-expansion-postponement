import FrontierResearch.RigidList
import FrontierResearch.SignedRules

namespace FrontierResearch.Component
open FiniteTable RuleRoute RigidList SortPaths Alternating Interval RuleColour Barrier
universe u
variable {S : Type u} {P : Spec S} {T : Table S} {s t p : S}
  {Γ : List (Tm S)} {m A : Tm S}

/-- Either kind of obstruction must occur on an odd return itself.
    The axiom target in the second alternative can be outside the component. -/
def Obstruction (P : Spec S) :=
  ∃ t, Path P t t true ∧ (Active P t ∨ Binds P t t)

theorem moveOdd (w : Path P s s true) (e : Together P s t) : Path P t t true := by
  obtain ⟨⟨a, l⟩, ⟨b, r⟩⟩ := e
  cases a <;> cases b
  · exact (r.append w).append l
  · exact r.append l
  · exact r.append l
  · exact (r.append w).append l

private theorem across (e : Together P s t) (d : Together P s p) :
    Together P t p := ⟨e.2.trans d.1, d.2.trans e.1⟩

theorem locate (w : Path P s s true) (h : Opportunity P s) : Obstruction P := by
  obtain ⟨t, e, a | ⟨u,v,r,b,f,i,j⟩⟩ := h
  · exact ⟨t, moveOdd w e, .inl a⟩
  · exact ⟨t, moveOdd w e, .inr ⟨u,v,r,b,f,across e i,across e j⟩⟩

theorem finite (bad : ¬ EP T.spec) : Obstruction T.spec := by
  obtain ⟨I, k⟩ := tight T.spec
  obtain ⟨x, z⟩ := nonempty bad I
  obtain ⟨s, h⟩ := (k.exactly.2 z.1).2.1
  have a : Live I s := ⟨x, z, _, .red .refl, h⟩
  obtain ⟨s', l, d⟩ := RuleRoute.choose T a
  have w : Path T.spec s' s' true :=
    Classical.byContradiction fun n => LocalSign.excludeAt n d k l
  exact locate w (opportunity k d l)

/-- Every supporting table of a failing judgment contains both
    features in one component. -/
theorem obstruction (e : In T P) (h : D T.spec Γ m A) (bad : ¬ Final P Γ m A) :
    Obstruction T.spec := by
  apply finite
  intro ep
  apply bad
  rcases ep Γ m A h with g | ⟨X, q, z, w, b⟩
  · exact .inl (SignedRules.enlarge e g)
  · exact .inr ⟨X, q, SignedRules.enlarge e z, SignedRules.enlarge e w, b⟩

private theorem liftPath {b : Bool} (e : In T P) (w : Path T.spec s t b) :
    Path P s t b := by
  induction w with
  | nil => exact .nil
  | dom _ r i => exact .dom i (e.2 r)
  | cod _ r i => exact .cod i (e.2 r)

private theorem together (e : In T P) (w : Together T.spec s t) : Together P s t := by
  obtain ⟨⟨_, l⟩, ⟨_, r⟩⟩ := w
  exact ⟨⟨_, liftPath e l⟩, ⟨_, liftPath e r⟩⟩

theorem enlarge (e : In T P) (o : Obstruction T.spec) : Obstruction P := by
  obtain ⟨t, w, ⟨a,b,c,h,g⟩ | ⟨u,v,r,h,g,i,j⟩⟩ := o
  · exact ⟨t, liftPath e w, .inl ⟨a,b,c,e.1 h,e.2 g⟩⟩
  · exact ⟨t, liftPath e w, .inr ⟨u,v,r,e.1 h,e.2 g,together e i,together e j⟩⟩

theorem supported (e : In T P) (ok : ¬ Obstruction T.spec) (h : D T.spec Γ m A) :
    Final P Γ m A :=
  Classical.byContradiction fun bad => ok (obstruction e h bad)

theorem postponement (ok : ¬ Obstruction P) : EP P := by
  intro Γ m A h
  obtain ⟨T, e, g⟩ := support h
  exact supported e (fun o => ok (enlarge e o)) g

end FrontierResearch.Component
