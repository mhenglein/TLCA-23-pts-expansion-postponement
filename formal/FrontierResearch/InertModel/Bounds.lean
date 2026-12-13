import FrontierResearch.InertModel.Relation

namespace FrontierResearch.InertModel
open Tm Regular Root Spines RuleColour FamilyRoute RuleRoute Maximal
universe u
variable {S : Type u} {P : Spec S} {K J L U : Class P} {x y z : Node P} {s : S}

theorem variance (left : Sub K J) (right : Sub L U) :
    Sub (F J L) (F K U) :=
  fun _ h => ⟨h.1, fun _ _ a b => right (h.2 a (left b))⟩

structure Bounds (P : Spec S) where
  lo : Class P
  hi : Class P
  sub : Sub lo hi
  pass : Sub lo (F hi lo)
  bound : Sub (F lo hi) hi

def Tight (B : Bounds P) :=
  ∀ C : Bounds P, Sub B.lo C.lo → Sub C.hi B.hi → Sub C.lo B.lo ∧ Sub B.hi C.hi

private abbrev Votes (P : Spec S) := SetOf (Node P × Bool)
private def yes (V : Votes P) : Class P := fun x => V (x, true)
private def may (V : Votes P) : Class P := fun x => ¬ V (x, false)

private def Admits (V : Votes P) :=
  Sub (yes V) (may V) ∧ Sub (yes V) (F (may V) (yes V)) ∧
    Sub (F (yes V) (may V)) (may V)

private theorem chain (C : SetOf (Votes P)) (lin : Maximal.Chain C)
    (v : ∀ V, C V → Admits V) : Admits (Maximal.join C) := by
  have incl {A} (a : C A) : Sub (yes A) (yes (Maximal.join C)) :=
    fun _ h => ⟨A,a,h⟩
  have excl {A} (a : C A) : Sub (may (Maximal.join C)) (may A) :=
    fun _ h k => h ⟨A,a,k⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨A, a, p⟩ ⟨B, b, q⟩
    rcases lin a b with l | l
    · exact (v B b).1 (x := x) (l p) q
    · exact (v A a).1 (x := x) p (l q)
  · rintro x ⟨A, a, p⟩
    exact variance (excl a) (incl a) ((v A a).2.1 (x := x) p)
  · rintro x g ⟨A, a, q⟩
    exact (v A a).2.2 (x := x) (variance (incl a) (excl a) g) q

theorem tight (P : Spec S) : ∃ B : Bounds P, Tight B := by
  obtain ⟨V, ⟨s, t, u⟩, max⟩ := Maximal.existsMax (chain (P := P))
  refine ⟨⟨yes V, may V, s, t, u⟩, ?_⟩
  intro B l r
  let W : Votes P := fun (x, b) => if b then B.lo x else ¬ B.hi x
  have e : may W = B.hi := by
    funext x
    exact propext (Classical.not_not)
  have a : Admits W := by
    unfold Admits
    rw [e]
    exact ⟨B.sub, B.pass, B.bound⟩
  have m : Maximal.Sub W V := by
    apply max W a
    rintro ⟨x, b⟩ h
    cases b with
    | false => exact Classical.byContradiction (fun n => r (x := x) (Classical.byContradiction n) h)
    | true => exact l (x := x) h
  exact ⟨fun x h => m (x := (x,true)) h,
    fun x h => Classical.byContradiction fun n => h (m (x := (x,false)) n)⟩

variable {I : Bounds P}

theorem Tight.exact (k : Tight I) : Sub (F I.hi I.lo) I.lo ∧ Sub I.hi (F I.lo I.hi) :=
  k ⟨_,_, variance I.sub I.sub, variance I.bound I.pass, variance I.pass I.bound⟩ I.pass I.bound

def Gap (I : Bounds P) (x : Node P) := I.hi x ∧ ¬ I.lo x
def Live (I : Bounds P) (s : S) := ∃ x, Gap I x ∧ Mark x s

theorem witness (k : Tight I) (g : Gap I x) :
    ∃ y z, Call x y z ∧ I.hi y ∧ ¬ I.lo z := by
  apply Classical.byContradiction
  intro bad
  refine g.2 (k.exact.1 ⟨(k.exact.2 g.1).1, ?_⟩)
  intro y z c h
  exact Classical.byContradiction fun u => bad ⟨y,z,c,h,u⟩

theorem descend (k : Tight I) (g : Gap I x) :
    ∃ y z, Call x y z ∧ (Gap I y ∨ Gap I z) := by
  obtain ⟨y,z,c,h,u⟩ := witness k g
  refine ⟨y,z,c,?_⟩
  by_cases l : I.lo y
  · exact .inr ⟨(k.exact.2 g.1).2 c l,u⟩
  · exact .inl ⟨h,l⟩

theorem marked (k : Tight I) (g : Gap I x) : ∃ s, Live I s := by
  obtain ⟨_,_,c,_⟩ := witness k g
  obtain ⟨s,a⟩ := c.sorted (k.exact.2 g.1).1
  exact ⟨s,x,g,a⟩

theorem liveUnsafe (k : Tight I) (g : Live I s) : ¬ Safe P s := by
  obtain ⟨_,h,u⟩ := g
  obtain ⟨_,_,c,_⟩ := witness k h
  exact c.notSafe u

theorem liveActive (k : Tight I) (g : Live I s) : ¬ Inert P s :=
  fun i => liveUnsafe k g (safeOfInert i)

theorem complete (k : Tight I) (n : ∀ s, ¬ Live I s) : Model I.lo := by
  have sup : Sub I.hi I.lo := by
    intro x h
    apply Classical.byContradiction
    intro bad
    obtain ⟨s,g⟩ := marked k (x := x) ⟨h,bad⟩
    exact n s g
  intro x
  exact ⟨fun h => variance I.sub (fun _ g => g) (I.pass h),
    fun h => sup (I.bound (variance (fun _ g => g) I.sub h))⟩

end FrontierResearch.InertModel
