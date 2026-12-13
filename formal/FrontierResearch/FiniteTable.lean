import FrontierResearch.Guard

/-! A finite list of axiom and product entries suffices to replay any
    one proof. The source specification can itself be infinite. -/
namespace FrontierResearch.FiniteTable
open Tm Guard
universe u v
variable {S : Type u} {Z : Type v} {P : Spec S} {k : Mode} {Γ : List (Tm S)} {m A : Tm S}

structure Table (S : Type u) where
  axs : List (S × S)
  rules : List (S × S × S)
  deriving DecidableEq

def Table.spec (t : Table S) : Spec S where
  ax a b := (a, b) ∈ t.axs
  rule a b c := (a, b, c) ∈ t.rules

def In (t : Table S) (P : Spec S) :=
  (∀ {a b}, (a, b) ∈ t.axs → P.ax a b) ∧
  (∀ {a b c}, (a, b, c) ∈ t.rules → P.rule a b c)

private def Enough (P : Spec S) (G : Spec S → Prop) :=
  ∃ t : Table S, In t P ∧ ∀ Q, In t Q → G Q

private theorem Enough.both {G H K : Spec S → Prop} (x : Enough P G) (y : Enough P H)
    (f : ∀ Q, G Q → H Q → K Q) : Enough P K := by
  obtain ⟨l, gl, xl⟩ := x
  obtain ⟨r, gr, yr⟩ := y
  refine ⟨⟨l.axs ++ r.axs, l.rules ++ r.rules⟩, ⟨?_, ?_⟩, ?_⟩
  · exact fun a => (List.mem_append.mp a).elim gl.1 gr.1
  · exact fun a => (List.mem_append.mp a).elim gl.2 gr.2
  · intro Q h
    exact f Q (xl Q ⟨fun a => h.1 (List.mem_append.mpr (.inl a)),
                      fun a => h.2 (List.mem_append.mpr (.inl a))⟩)
              (yr Q ⟨fun a => h.1 (List.mem_append.mpr (.inr a)),
                      fun a => h.2 (List.mem_append.mpr (.inr a))⟩)

private theorem singleRule {a b c : S} (r : P.rule a b c) :
    Enough P (fun Q => Q.rule a b c) := by
  refine ⟨⟨[], [(a,b,c)]⟩, ⟨by simp, ?_⟩, fun Q h => h.2 (by simp)⟩
  intro x y z p
  simp only [List.mem_singleton, Prod.mk.injEq] at p
  obtain ⟨rfl, rfl, rfl⟩ := p
  exact r

theorem support (h : Has P k Γ m A) :
    ∃ t : Table S, In t P ∧ Has t.spec k Γ m A := by
  suffices Enough P (fun Q => Has Q k Γ m A) by
    obtain ⟨t, g, v⟩ := this
    exact ⟨t, g, v t.spec ⟨fun a => a, fun a => a⟩⟩
  induction h with
  | @ax a b p =>
    refine ⟨⟨[(a,b)], []⟩, ⟨?_, by simp⟩, fun Q h => .ax (h.1 (by simp))⟩
    intro x y q
    simp only [List.mem_singleton, Prod.mk.injEq] at q
    obtain ⟨rfl, rfl⟩ := q
    exact p
  | start _ i =>
    obtain ⟨t, g, v⟩ := i
    exact ⟨t, g, fun Q h => .start (v Q h)⟩
  | wk _ _ i j => exact i.both j (fun _ a b => .wk a b)
  | @prod Γ A B s t u _ _ r i j =>
    have ij := i.both (K := fun Q => Has Q k Γ A (sort s) ∧ Has Q k (A :: Γ) B (sort t))
      j (fun _ a b => ⟨a,b⟩)
    exact ij.both (singleRule r) (fun _ a b => .prod a.1 a.2 b)
  | abs _ _ i j => exact i.both j (fun _ a b => .abs a b)
  | app _ _ i j => exact i.both j (fun _ a b => .app a b)
  | conv e _ _ r i j => exact i.both j (fun _ a b => .conv e a b r)
  | reduce e _ r i =>
    obtain ⟨t, g, v⟩ := i
    exact ⟨t, g, fun Q h => .reduce e (v Q h) r⟩

theorem translate {Q : Spec Z} (f : S → Z)
    (a : ∀ {x y}, P.ax x y → Q.ax (f x) (f y))
    (b : ∀ {x y z}, P.rule x y z → Q.rule (f x) (f y) (f z))
    (h : Has P k Γ m A) :
    Has Q k (Γ.map (changeSort f)) (changeSort f m) (changeSort f A) := by
  induction h with
  | ax p => exact .ax (a p)
  | start _ i => rw [renames]; exact .start i
  | wk _ _ i j => rw [renames, renames]; exact .wk i j
  | prod _ _ r i j => exact .prod i j (b r)
  | abs _ _ i j => exact .abs i j
  | app _ _ i j => rw [instanceEq]; exact .app i j
  | conv e _ _ r i j => exact .conv e i j (converts f r)
  | reduce e _ r i => exact .reduce e i (reduces f r)

def Table.map (t : Table S) (f : S → Z) : Table Z :=
  ⟨t.axs.map (fun (a,b) => (f a, f b)),
    t.rules.map (fun (a,b,c) => (f a, f b, f c))⟩

theorem encode {t : Table S} (f : S → Z) (h : Has t.spec k Γ m A) :
    Has (t.map f).spec k (Γ.map (changeSort f)) (changeSort f m) (changeSort f A) :=
  translate f (fun r => List.mem_map.mpr ⟨_, r, rfl⟩)
    (fun r => List.mem_map.mpr ⟨_, r, rfl⟩) h

def names : Tm S → List S
  | sort s => [s]
  | var _ => []
  | app a b | lam a b | pi a b => names a ++ names b

def Table.names (t : Table S) :=
  t.axs.flatMap (fun (a,b) => [a,b]) ++ t.rules.flatMap (fun (a,b,c) => [a,b,c])

theorem decode {t : Table S} {f : S → Z} {g : Z → S} (v : In t P)
    (ok : ∀ a ∈ t.names, g (f a) = a) :
    (∀ {x y}, (t.map f).spec.ax x y → P.ax (g x) (g y)) ∧
    (∀ {x y z}, (t.map f).spec.rule x y z → P.rule (g x) (g y) (g z)) := by
  constructor
  · intro x y p
    obtain ⟨⟨a,b⟩, h, q⟩ := List.mem_map.mp p
    change (f a, f b) = (x,y) at q
    cases q
    have r : ∀ u ∈ [a,b], g (f u) = u := fun u m =>
      ok u (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨_, h, m⟩)))
    rw [r a (by simp), r b (by simp)]
    exact v.1 h
  · intro x y z p
    obtain ⟨⟨a,b,c⟩, h, q⟩ := List.mem_map.mp p
    change (f a, f b, f c) = (x,y,z) at q
    cases q
    have r : ∀ u ∈ [a,b,c], g (f u) = u := fun u m =>
      ok u (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_, h, m⟩)))
    rw [r a (by simp), r b (by simp), r c (by simp)]
    exact v.2 h

theorem roundTrip {f : S → Z} {g : Z → S} (x : Tm S)
    (ok : ∀ a ∈ names x, g (f a) = a) :
    changeSort g (changeSort f x) = x := by
  induction x with
  | var => rfl
  | sort s => exact congrArg sort (ok s (by simp [names]))
  | app a b i j | lam a b i j | pi a b i j =>
    have l := i (fun s h => ok s (List.mem_append.mpr (.inl h)))
    have r := j (fun s h => ok s (List.mem_append.mpr (.inr h)))
    simp only [changeSort, l, r]

theorem numbering [DecidableEq S] (q : S) (l : List S) :
    ∃ (f : S → Fin (l.length+1)) (g : Fin (l.length+1) → S), ∀ s ∈ l, g (f s) = s := by
  induction l with
  | nil => exact ⟨fun _ => 0, fun _ => q, by simp⟩
  | cons a l i =>
    obtain ⟨f,g,v⟩ := i
    refine ⟨fun s => if s = a then 0 else (f s).succ,
      Fin.cases a g, ?_⟩
    intro s h
    by_cases e : s = a
    · subst s; simp
    · have m := (List.mem_cons.mp h).resolve_left e
      simp only [if_neg e, Fin.cases_succ, v _ m]


/-- Preserve the given judgment in a numbered table, and permit
    exact decoding of its context and any further target subject U. -/
theorem number [DecidableEq S] (q : S) (h : Has P k Γ m A) (U : Tm S) :
    ∃ (n : Nat) (t : Table (Fin (n+1))) (f : S → Fin (n+1)) (g : Fin (n+1) → S),
      Has t.spec k (Γ.map (changeSort f)) (changeSort f m) (changeSort f A) ∧
      (∀ {x y}, t.spec.ax x y → P.ax (g x) (g y)) ∧
      (∀ {x y z}, t.spec.rule x y z → P.rule (g x) (g y) (g z)) ∧
      (Γ.map (changeSort f)).map (changeSort g) = Γ ∧
      changeSort g (changeSort f U) = U := by
  obtain ⟨r, v, d⟩ := support h
  obtain ⟨f,g,ok⟩ := numbering q (r.names ++ (Γ.flatMap names ++ names U))
  obtain ⟨a,b⟩ := decode (f := f) (g := g) v
    (fun s m => ok s (List.mem_append.mpr (.inl m)))
  refine ⟨_, r.map f, f, g, encode f d, a, b, ?_, ?_⟩
  · rw [List.map_map]
    conv => rhs; rw [← List.map_id (l := Γ)]
    apply List.map_congr_left
    intro x j
    exact roundTrip x (fun s m => ok s (List.mem_append.mpr
      (.inr (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨_,j,m⟩))))))
  · exact roundTrip U (fun s m => ok s
      (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr m)))))

end FrontierResearch.FiniteTable
