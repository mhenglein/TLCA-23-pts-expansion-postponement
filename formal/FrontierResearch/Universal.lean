import FrontierResearch.FiniteTable

namespace FrontierResearch.Universal
open Tm Guard FiniteTable
universe u

abbrev Code := Option (Table Nat × Nat)
def tag (t : Table Nat) (n : Nat) : Code := some (t,n)

def Ω : Spec Code where
  ax
    | some (t,i), some (r,j) => t = r ∧ t.spec.ax i j
    | none, none => True
    | _, _ => False
  rule
    | _, none, none => True
    | some (t,i), some (r,j), some (s,k) => t = r ∧ t = s ∧ t.spec.rule i j k
    | _, _, _ => False

def axDec (a b : Code) : Decidable (Ω.ax a b) := by
  cases a <;> cases b <;> simp only [Ω, Table.spec] <;> infer_instance

def ruleDec (a b c : Code) : Decidable (Ω.rule a b c) := by
  cases a <;> cases b <;> cases c <;> simp only [Ω, Table.spec] <;> infer_instance

/-- Retain just the indicated table. All other tags become the fresh sort. -/
def select (t : Table Nat) : Code → Option Nat
  | none => none
  | some (r,i) => if r = t then some i else none

def extra (t : Table Nat) := extendBy t.spec (fun _ => False) (fun _ => True)

theorem projectAx (t : Table Nat) {a b : Code} (h : Ω.ax a b) :
    (extra t).ax (select t a) (select t b) := by
  match a, b with
  | none, none => trivial
  | none, some _ | some _, none => cases h
  | some (r,i), some (s,j) =>
    obtain ⟨rfl, p⟩ := h
    by_cases e : r = t
    · subst r; simp only [select, if_true]; exact p
    · simp only [select, if_neg e]; trivial

theorem projectRule (t : Table Nat) {a b c : Code} (h : Ω.rule a b c) :
    (extra t).rule (select t a) (select t b) (select t c) := by
  match a, b, c with
  | a, none, none => cases select t a <;> trivial
  | none, some _, _ | none, none, some _ | some _, none, some _ |
    some _, some _, none => cases h
  | some (r,i), some (s,j), some (w,k) =>
    obtain ⟨rfl, rfl, p⟩ := h
    by_cases e : r = t
    · subst r; simp only [select, if_true]; exact p
    · simp only [select, if_neg e]; trivial

theorem retraction (t : Table Nat) :
    changeSort (select t) ∘ changeSort (tag t) = up := by
  funext m
  change changeSort (select t) (changeSort (tag t) m) = changeSort some m
  induction m <;> simp only [changeSort, *, tag, select, if_true]

variable {t : Table Nat} {Δ : List (Tm Nat)} {x A : Tm Nat} {k : Mode}

theorem inject (d : Has t.spec k Δ x A) :
    Has Ω k (Δ.map (changeSort (tag t))) (changeSort (tag t) x) (changeSort (tag t) A) :=
  translate (tag t) (fun h => ⟨rfl, h⟩) (fun h => ⟨rfl, rfl, h⟩) d

/-- An R sorting in Ω on the image of one table returns to that table.
    No axiom is assumed at the output sort. -/
theorem retrieve {s : Code}
    (d : R Ω (Δ.map (changeSort (tag t))) (changeSort (tag t) x) (sort s)) :
    select t s ≠ none ∧ R t.spec Δ x (sort ((select t s).getD 0)) := by
  have b := translate (select t) (projectAx t) (projectRule t) d
  have w := congrFun (retraction t) x
  change changeSort (select t) (changeSort (tag t) x) = up x at w
  rw [List.map_map, retraction, w] at b
  have old : Old (Δ.map up) := by
    intro y h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact cleanUp _
  obtain ⟨c,h⟩ := reflectExtension 0 b old (cleanUp x)
  have e : back 0 ∘ up = id := funext (backUp (0 : Nat))
  rw [List.map_map, e, List.map_id, backUp] at h
  exact ⟨c,h⟩

variable {S : Type u} {P : Spec S}

/-- No particular output sort is requested. -/
def Preserve (P : Spec S) :=
  ∀ {Γ T U p}, R P Γ T (sort p) → Red T U → ∃ q, R P Γ U (sort q)

theorem atTable (h : Preserve Ω) (a : Table Nat) : Preserve a.spec := by
  intro Γ T U p d r
  obtain ⟨_,u⟩ := h (inject d) (reduces (tag a) r)
  exact ⟨_, (retrieve u).2⟩

def FiniteTest := ∀ n (a : Table (Fin (n+1))), Preserve a.spec

theorem finite (h : Preserve Ω) : FiniteTest := by
  intro n a Γ T U p d r
  let f := @Fin.val (n+1)
  let g : Nat → Fin (n+1) := fun i => if w : i < n+1 then ⟨i,w⟩ else 0
  have inv (s : Fin (n+1)) : g (f s) = s := by simp only [g, f, dif_pos s.isLt]
  have back (x : Tm (Fin (n+1))) := roundTrip (g := g) (f := f) x (fun s _ => inv s)
  have keep : In a a.spec := ⟨fun w => w, fun w => w⟩
  obtain ⟨m,b⟩ := decode (g := g) (f := f) keep (fun s _ => inv s)
  obtain ⟨_,u⟩ := atTable h _ (encode f d) (reduces f r)
  have y := translate g m b u
  have v : changeSort g ∘ changeSort f = id := funext back
  rw [List.map_map, v, List.map_id, back] at y
  exact ⟨_,y⟩

theorem transfer [DecidableEq S] (h : FiniteTest) : Preserve P := by
  intro Γ T U p d r
  obtain ⟨i,a,f,g,w,m,n,v,z⟩ := number p d U
  obtain ⟨_,u⟩ := h i a w (reduces f r)
  have y := translate g m n u
  rw [v,z] at y
  exact ⟨_,y⟩

theorem sufficient (h : Preserve P) : EP P := by
  apply Repair.sufficient
  intro Γ A B C p w r
  obtain ⟨q, d⟩ := h w (.pi .refl r)
  exact ⟨C,q,.refl,d⟩

theorem necessary (h : EP P) : Preserve P := by
  intro Γ T U p w r
  exact ⟨p, Repair.exactSort (Repair.drop (h _ _ _ (Subject.reduction (Subject.sound w) r)))⟩

theorem criterion : EP P ↔ Preserve P := ⟨necessary, sufficient⟩

end FrontierResearch.Universal
