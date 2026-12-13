import FrontierResearch.Uniqueness

namespace FrontierResearch.Marks
open Tm
universe u
variable {S : Type u}

/-- Use a fresh symbol for K. A binary mark is always fully applied.
    Reuse capture-free substitution and renaming of the ordinary syntax. -/
abbrev Raw (S : Type u) := Tm (Option S)
def keep (m n : Raw S) : Raw S := app (app (sort none) m) n

/-- Full compatible one-step reduction, including the discarded branch. -/
inductive Step : Raw S → Raw S → Prop
  | beta {A b a} : Step (app (lam A b) a) (b.inst a)
  | drop {m n} : Step (keep m n) m
  | fn {m n a} : Step m n → Step (app m a) (app n a)
  | arg {m n f} : Step m n → Step (app f m) (app f n)
  | ann {m n b} : Step m n → Step (lam m b) (lam n b)
  | body {m n A} : Step m n → Step (lam A m) (lam A n)
  | dom {m n B} : Step m n → Step (pi m B) (pi n B)
  | cod {m n A} : Step m n → Step (pi A m) (pi A n)

inductive Steps : Raw S → Raw S → Prop
  | refl {m} : Steps m m
  | cons {m n p} : Step m n → Steps n p → Steps m p

variable {m n a b f g p : Raw S}

theorem Steps.trans (r : Steps m n) (s : Steps n p) : Steps m p := by
  induction r with
  | refl => exact s
  | cons h _ i => exact .cons h (i s)

private theorem Steps.map (r : Steps m n) (F : Raw S → Raw S)
    (h : ∀ {x y}, Step x y → Step (F x) (F y)) : Steps (F m) (F n) := by
  induction r with
  | refl => exact .refl
  | cons t _ i => exact .cons (h t) i

theorem Steps.app (r : Steps f g) (s : Steps a b) : Steps (app f a) (app g b) :=
  (r.map (fun x => Tm.app x a) Step.fn).trans (s.map (Tm.app g) Step.arg)

theorem Steps.lam (r : Steps f g) (s : Steps a b) : Steps (lam f a) (lam g b) :=
  (r.map (fun x => Tm.lam x a) Step.ann).trans (s.map (Tm.lam g) Step.body)

theorem Steps.pi (r : Steps f g) (s : Steps a b) : Steps (pi f a) (pi g b) :=
  (r.map (fun x => Tm.pi x a) Step.dom).trans (s.map (Tm.pi g) Step.cod)

theorem Steps.keep (r : Steps f g) (s : Steps a b) : Steps (keep f a) (keep g b) :=
  .app (.app .refl r) s

def SN (m : Raw S) := Acc (fun y x => Step x y) m

inductive Part : Raw S → Raw S → Prop
  | fn {f a : Raw S} : Part f (app f a)
  | arg {f a : Raw S} : Part a (app f a)
  | ann {A b : Raw S} : Part A (lam A b)
  | body {A b : Raw S} : Part b (lam A b)
  | dom {A B : Raw S} : Part A (pi A B)
  | cod {A B : Raw S} : Part B (pi A B)

private def Below (y x : Raw S) := Step x y ∨ Part y x

private theorem addParts (h : SN m) : Acc Below m := by
  induction h with
  | intro x old outer =>
    clear old
    change ∀ y, Step x y → Acc Below y at outer
    induction x with
    | var | sort =>
      constructor
      rintro y (r | p)
      · exact outer _ r
      · cases p
    | app f a l r =>
      constructor
      rintro y (s | p)
      · exact outer _ s
      · cases p with
        | fn => exact l fun _ e => (outer _ (.fn e)).inv (.inr .fn)
        | arg => exact r fun _ e => (outer _ (.arg e)).inv (.inr .arg)
    | lam A b l r =>
      constructor
      rintro y (s | p)
      · exact outer _ s
      · cases p with
        | ann => exact l fun _ e => (outer _ (.ann e)).inv (.inr .ann)
        | body => exact r fun _ e => (outer _ (.body e)).inv (.inr .body)
    | pi A B l r =>
      constructor
      rintro y (s | p)
      · exact outer _ s
      · cases p with
        | dom => exact l fun _ e => (outer _ (.dom e)).inv (.inr .dom)
        | cod => exact r fun _ e => (outer _ (.cod e)).inv (.inr .cod)

inductive Inside : Raw S → Raw S → Prop
  | part {m n : Raw S} : Part m n → Inside m n
  | more {m n f : Raw S} : Inside m n → Part n f → Inside m f

/-- Every reduct of a proper subterm is available to the induction. -/
theorem descend {Q : Raw S → Prop} (h : SN m)
    (prove : ∀ x, (∀ y z, Inside y x → Steps y z → Q z) → Q x) : Q m := by
  have all : ∀ x : Raw S, Acc Below x →
      (∀ z, Steps x z → Q z) ∧ (∀ y z, Inside y x → Steps y z → Q z) := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      have sub : ∀ y z, Inside y x → Steps y z → Q z := by
        intro y z t q
        cases t with
        | part p => exact (ih _ (.inr p)).1 _ q
        | more p v => exact (ih _ (.inr v)).2 _ _ p q
      refine ⟨?_, sub⟩
      intro z r
      cases r with
      | cons s q => exact (ih _ (.inl s)).1 _ q
      | refl => exact prove x sub
  exact (all _ (addParts h)).1 _ .refl

end FrontierResearch.Marks
