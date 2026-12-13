import FrontierResearch.InertModel.Compare

namespace FrontierResearch.InertModel
open RuleRoute FamilyRoute Maximal FiniteTable
universe u
variable {S : Type u} {P : Spec S} {s : S} {b : Bool}
  {I : Bounds P} {x y z : Node P}

def Colour (s : S) (b : Bool) (x : Node P) := ∃ t, Mark x t ∧ Path P s t b

theorem Colour.spread (p : Colour s b x) (c : Call x y z) :
    Colour s (!b) y ∧ Colour s b z := by
  obtain ⟨_,u,w⟩ := p
  obtain ⟨_,_,r,m,n⟩ := c.step u
  exact ⟨⟨_,m,.dom w r⟩,⟨_,n,.cod w r⟩⟩

private def accept (I : Bounds P) (s : S) : Class P :=
  fun x => I.lo x ∨ (I.hi x ∧ Colour s false x)

private def retain (I : Bounds P) (s : S) : Class P :=
  fun x => I.hi x ∧ (Colour s true x → I.lo x)

private theorem includeOld (I : Bounds P) (s : S) : Sub I.lo (accept I s) :=
  fun _ l => .inl l

private theorem withinOld (I : Bounds P) (s : S) : Sub (retain I s) I.hi :=
  fun _ u => u.1

/-- A call flips the sign on its argument and keeps it on its result.
    Decisions on uncoloured nodes can stay as they were. -/
private theorem enlarge (k : Tight I) (s : S) :
    Sub (accept I s) (F (retain I s) (accept I s)) := by
  rintro x (l | ⟨h,p⟩)
  · exact variance (withinOld I s) (includeOld I s) (I.pass l)
  have a := k.exact.2 h
  refine ⟨a.1,?_⟩
  intro y z c u
  obtain ⟨r,t⟩ := p.spread c
  exact .inr ⟨a.2 c (u.2 r),t⟩

private theorem shrink (k : Tight I) (s : S) :
    Sub (F (accept I s) (retain I s)) (retain I s) := by
  intro x a
  refine ⟨I.bound (variance (includeOld I s) (withinOld I s) a), ?_⟩
  intro p
  refine k.exact.1 ⟨a.1,?_⟩
  intro y z c u
  obtain ⟨r,t⟩ := p.spread c
  exact (a.2 c (.inr ⟨u,r⟩)).2 t

theorem odd (k : Tight I) (v : Live I s) (t : Bottom P (Live I) s) : Path P s s true := by
  apply Classical.byContradiction
  intro n
  have ok : Sub (accept I s) (retain I s) := by
    rintro x (l | ⟨u,p,m,w⟩)
    · exact ⟨I.sub l,fun _ => l⟩
    refine ⟨u,?_⟩
    rintro ⟨q,b,y⟩
    exact Classical.byContradiction fun no => conflictAt n t k (x := x) ⟨u,no⟩ m b w y
  have a := (k ⟨_,_,ok,enlarge k s,shrink k s⟩ (includeOld I s) (withinOld I s)).1
  obtain ⟨x,g,r⟩ := v
  exact g.2 (a (x := x) (.inr ⟨g.1,s,r,.nil⟩))

theorem fixedSafe {A : Table S} (h : ∀ ⦃s⦄, Path A.spec s s true → Safe A.spec s) :
    ∃ K : Class A.spec, Model K := by
  obtain ⟨I,k⟩ := tight A.spec
  refine ⟨I.lo, complete k ?_⟩
  intro s y
  obtain ⟨_,v,m⟩ := choose A (live := Live I) y
  exact liveUnsafe k v (h (odd k v m))

theorem fixed {A : Table S} (h : ∀ ⦃s⦄, Path A.spec s s true → Inert A.spec s) :
    ∃ K : Class A.spec, Model K :=
  fixedSafe (fun _ g => safeOfInert (h g))

end FrontierResearch.InertModel
