import FrontierResearch.SpineDepth
import FrontierResearch.Uniqueness

namespace FrontierResearch.Diagonal
open Tm Regular Uniqueness Saturation SpineDepth
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {m a f g T U V A B : Tm S}
  {args : List (Tm S)} {w z : List Dir} {E : Mask} {i j : Nat}

/-- Only the two repeated terms need type uniqueness. A variable with
    any spine has it even in a nonfunctional specification. -/
def UniqueAt (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  ∀ {T U}, D P Γ m T → D P Γ m U → Conv T U

theorem uniqueHead (h : AtHead i m) : UniqueAt P Γ m := by
  induction h with
  | var =>
    intro T U d e
    cases view d with
    | varAt l p =>
      cases view e with
      | varAt k q => cases lookupEq l k; exact p.symm.trans q
  | app _ ih =>
    intro T U d e
    cases view d with
    | app x _ p =>
      cases view e with
      | app y _ q => exact p.symm.trans ((convSub (piParts (ih x y)).2 _).trans q)

/-- One codomain for each earlier argument and one domain for the last. -/
def word : List (Tm S) → List Dir
  | [] => [.dom]
  | a :: l => .cod (Live a) :: word l

private theorem peel (h : D P Γ (Spines.feed f args) U) (d : Can empty w U) :
    ∃ T, D P Γ f T ∧ Can empty (args.map (fun a => Dir.cod (Live a)) ++ w) T := by
  induction args generalizing f with
  | nil => exact ⟨_, h, d⟩
  | cons a rest ih =>
    obtain ⟨_, b, p⟩ := ih h
    cases view b with
    | app v _ c => exact ⟨_, v, (reflect (p.conv c.symm)).cod⟩

theorem forward (x : UniqueAt P Γ f) (y : UniqueAt P Γ g)
    (u : D P Γ f T) (v : D P Γ g V) (h : D P Γ (app (Spines.feed f args) g) U)
    (p : Can empty w V) : Can empty (word args ++ w) T := by
  have eq : word args ++ w = args.map (fun a => Dir.cod (Live a)) ++ (.dom :: w) := by
    clear h
    induction args with
    | nil => rfl
    | cons _ _ ih => exact congrArg (List.cons _) ih
  rw [eq]
  cases view h with
  | app b a _ =>
    obtain ⟨_, d, k⟩ := peel b (p.conv (y v a)).dom
    exact k.conv (x d u)

/-- A chain is nonempty. The intermediate type and context agree
    exactly at each join. No call has a prescribed result type. -/
inductive Chain (P : Spec S) (Γ : List (Tm S)) : Tm S → List Dir → Tm S → Prop
  | call {f g T U V : Tm S} {args : List (Tm S)} : UniqueAt P Γ f → UniqueAt P Γ g →
      D P Γ f T → D P Γ g V → D P Γ (app (Spines.feed f args) g) U →
      Chain P Γ T (word args) V
  | trans {T U V : Tm S} {w z : List Dir} : Chain P Γ T w U → Chain P Γ U z V → Chain P Γ T (w ++ z) V

theorem Chain.variables (l : Lookup Γ i T) (k : Lookup Γ j V)
    (h : D P Γ (app (Spines.feed (var i) args) (var j)) U) : Chain P Γ T (word args) V := by
  have v := valid h
  exact .call (uniqueHead .var) (uniqueHead .var) (v.vars l) (v.vars k) h

theorem Chain.prepend (c : Chain P Γ T w V) (d : Can empty z V) : Can empty (w ++ z) T := by
  induction c generalizing z with
  | call x y u v h => exact forward x y u v h d
  | trans _ _ i j => rw [List.append_assoc]; exact i (j d)

theorem Chain.positive (c : Chain P Γ T w V) : 0 < w.length := by
  induction c with
  | @call _ _ _ _ _ args => cases args <;> simp [word]
  | trans _ _ i _ => rw [List.length_append]; exact Nat.add_pos_left i _

def copies (w : List Dir) : Nat → List Dir
  | 0 => []
  | n+1 => w ++ copies w n

theorem repeatPath (c : Chain P Γ T w T) (n : Nat) : Can empty (copies w n) T := by
  induction n with
  | zero => exact ⟨_, .refl, .nil⟩
  | succ _ ih => exact c.prepend ih

/-- An early stop is possible only at a head introduced by a marked
    codomain move. The untraversed part must be nonempty. -/
inductive Exit : Mask → List Dir → Tm S → Prop
  | dom {E : Mask} {w : List Dir} {A B : Tm S} : Exit E w A → Exit E (.dom :: w) (.pi A B)
  | cod {E : Mask} {w : List Dir} {A B : Tm S} {l : Prop} : Exit (push E l) w B → Exit E (.cod l :: w) (.pi A B)
  | hit {E : Mask} {w : List Dir} {d : Dir} {i : Nat} {m : Tm S} : E i → AtHead i m → Exit E (d :: w) m

inductive Whole : List Dir → Tm S → Prop
  | nil {m : Tm S} : Whole [] m
  | dom {A B : Tm S} {w : List Dir} : Whole w A → Whole (.dom :: w) (.pi A B)
  | cod {A B : Tm S} {w : List Dir} {l : Prop} : Whole w B → Whole (.cod l :: w) (.pi A B)

theorem classify (d : Seen E w m) : Whole w m ∨ Exit E w m := by
  induction d with
  | nil => exact .inl .nil
  | dom _ ih => exact ih.imp Whole.dom Exit.dom
  | cod _ ih => exact ih.imp Whole.cod Exit.cod
  | @hit _ w _ _ e h =>
    cases w with
    | nil => exact .inl .nil
    | cons => exact .inr (.hit e h)

def height : Tm S → Nat
  | pi A B => max (height A) (height B) + 1
  | _ => 0

theorem bound (p : Whole w m) : w.length ≤ height m := by
  induction p with
  | nil => exact Nat.zero_le _
  | dom _ ih => exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_max_left _ _))
  | cod _ ih => exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_max_right _ _))

theorem escape (c : Chain P Γ T w T) (p : Red T U) (n : Nat)
    (short : ∀ {V}, Red U V → height V < n) :
    ∃ V, Red U V ∧ Exit empty (copies w n) V := by
  have long : n ≤ (copies w n).length := by
    clear short
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [copies, List.length_append, Nat.add_comm w.length]
      exact Nat.add_le_add ih c.positive
  obtain ⟨_, r, h⟩ := (repeatPath c n).conv (.red p)
  rcases classify h with x | y
  · exact (Nat.not_le_of_gt (short r) (Nat.le_trans long (bound x))).elim
  · exact ⟨_, r, y⟩

/-- A normal form, if present, identifies the position of the
    responsible binder in at most one more copy than its height. -/
theorem normalExit (c : Chain P Γ T w T) (p : Red T U) (normal : ∀ {V}, Red U V → V = U) :
    Exit empty (copies w (height U + 1)) U := by
  obtain ⟨_, q, e⟩ := escape c p (height U + 1) (by
    intro v r; rw [normal r]; exact Nat.lt_succ_self _)
  rwa [normal q] at e

def Quiet : List Dir → Prop
  | [] => True
  | .dom :: w => Quiet w
  | .cod l :: w => ¬ l ∧ Quiet w

theorem quietWord (h : ∀ a ∈ args, ¬ Live a) : Quiet (word args) := by
  induction args with
  | nil => trivial
  | cons a rest ih => exact ⟨h a (.head _), ih (fun b v => h b (.tail _ v))⟩

theorem quietAppend (x : Quiet w) (y : Quiet z) : Quiet (w ++ z) := by
  induction w with
  | nil => exact y
  | cons d _ ih =>
    cases d with
    | dom => exact ih x
    | cod => exact ⟨x.1, ih x.2⟩

private theorem noExit (d : Exit E w m) (closed : ∀ i, ¬ E i) (q : Quiet w) : False := by
  induction d with
  | hit e _ => exact closed _ e
  | dom _ ih => exact ih closed q
  | cod _ ih =>
    apply ih _ q.2
    intro i
    cases i with
    | zero => exact q.1
    | succ => exact closed _

theorem unbounded (c : Chain P Γ T w T) (q : Quiet w) (p : Red T U) (n : Nat) :
    ∃ V, Red U V ∧ Whole (copies w n) V := by
  have quiet : Quiet (copies w n) := by
    induction n with
    | zero => trivial
    | succ _ ih => exact quietAppend q ih
  obtain ⟨_, r, h⟩ := (repeatPath c n).conv (.red p)
  rcases classify h with x | y
  · exact ⟨_, r, x⟩
  · exact (noExit y (fun _ => id) quiet).elim

theorem impossible (c : Chain P Γ T w T) (q : Quiet w) (p : Red T U)
    (normal : ∀ {V}, Red U V → V = U) : False := by
  apply noExit (normalExit c p normal) (fun _ => id)
  suffices h : ∀ n, Quiet (copies w n) from h _
  intro n
  induction n with
  | zero => trivial
  | succ _ ih => exact quietAppend q ih

end FrontierResearch.Diagonal
