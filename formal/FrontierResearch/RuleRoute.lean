import FrontierResearch.FiniteTable

namespace FrontierResearch.RuleRoute
open FiniteTable
universe u
variable {S : Type u} {P : Spec S} {s t v : S} {b d : Bool}

/-- A rule (p,q,r) is read from the result r to either input.
    The bit counts moves to the domain modulo two. -/
inductive Path (P : Spec S) (s : S) : S → Bool → Prop where
  | nil : Path P s s false
  | dom {p q r : S} {b : Bool} : Path P s r b → P.rule p q r → Path P s p (!b)
  | cod {p q r : S} {b : Bool} : Path P s r b → P.rule p q r → Path P s q b

def Signed (P : Spec S) := ∀ s, ¬ Path P s s true

theorem Path.append (l : Path P s t b) (r : Path P t v d) : Path P s v (b ^^ d) := by
  induction r with
  | nil => simpa using l
  | @dom p q r k _ h i =>
    have e : (b ^^ !k) = !(b ^^ k) := by cases b <;> cases k <;> rfl
    rw [e]
    exact .dom i h
  | cod _ h i => exact .cod i h

theorem Signed.restrict {T : Table S} (h : Signed P) (e : In T P) : Signed T.spec := by
  have lift {x y b} (w : Path T.spec x y b) : Path P x y b := by
    induction w with
    | nil => exact .nil
    | dom _ r i => exact .dom i (e.2 r)
    | cod _ r i => exact .cod i (e.2 r)
  exact fun x w => h x (lift w)

def Reach (P : Spec S) (s t : S) := ∃ b, Path P s t b
theorem Reach.refl (P : Spec S) (s : S) : Reach P s s := ⟨_, .nil⟩
theorem Reach.trans (i : Reach P s t) (j : Reach P t v) : Reach P s v := by
  obtain ⟨_, l⟩ := i
  obtain ⟨_, r⟩ := j
  exact ⟨_, l.append r⟩

def Bottom (P : Spec S) (live : S → Prop) (s : S) :=
  ∀ ⦃t⦄, Reach P s t → live t → Reach P t s

/-- Remove one candidate for a strict successor, whether or not the
    chosen start changes. Only successors need to be on the list. -/
private theorem descend {live : S → Prop} (l : List S) (a : live s)
    (cover : ∀ t, live t → Reach P s t → ¬ Reach P t s → t ∈ l) :
    ∃ v, live v ∧ Bottom P live v := by
  induction l generalizing s with
  | nil =>
    refine ⟨s, a, ?_⟩
    intro t p h
    exact Classical.byContradiction (fun n => List.not_mem_nil (cover t h p n))
  | cons x l i =>
    by_cases k : live x ∧ Reach P s x ∧ ¬ Reach P x s
    · apply i k.1
      intro y h p n
      have z := cover y h (k.2.1.trans p) (fun e => k.2.2 (p.trans e))
      exact (List.mem_cons.mp z).resolve_left (fun e => n (e ▸ Reach.refl P _))
    · apply i a
      intro y h p n
      refine (List.mem_cons.mp (cover y h p n)).resolve_left ?_
      intro e
      cases e
      exact k ⟨h, p, n⟩

theorem choose (T : Table S) {live : S → Prop} (a : live s) :
    ∃ v, live v ∧ Bottom T.spec live v := by
  apply descend (T.rules.flatMap fun (p,q,_) => [p,q]) a
  rintro t _ ⟨_, w⟩ n
  cases w with
  | nil => exact (n (Reach.refl _ _)).elim
  | @dom p q r b _ h => exact List.mem_flatMap.mpr ⟨(t,q,r), h, .head _⟩
  | @cod p q r b _ h => exact List.mem_flatMap.mpr ⟨(p,t,r), h, .tail _ (.head _)⟩

/-- A return path would make one of the two closed walks odd. -/
theorem noLiveAt {live : S → Prop} (h : ¬ Path P s s true) (m : Bottom P live s)
    (l : Path P s t b) (r : Path P s t (!b)) (p : Reach P t v) : ¬ live v := by
  intro a
  obtain ⟨d, w⟩ := p.trans (m ((show Reach P s t from ⟨_, l⟩).trans p) a)
  cases b <;> cases d
  · exact h (r.append w)
  · exact h (l.append w)
  · exact h (l.append w)
  · exact h (r.append w)

theorem noLive {live : S → Prop} (h : Signed P) (m : Bottom P live s)
    (l : Path P s t b) (r : Path P s t (!b)) (p : Reach P t v) : ¬ live v :=
  noLiveAt (h s) m l r p

end FrontierResearch.RuleRoute
