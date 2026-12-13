import FrontierResearch.Universal

namespace FrontierResearch.Erasing
open Tm Regular Universal
universe u
variable {S : Type u} {m n : Tm S}

/-- Exactly one compatible contraction, also under binders and in annotations. -/
inductive One : Tm S → Tm S → Prop
  | beta {A b a} : One (app (lam A b) a) (b.inst a)
  | funPos {f g a} : One f g → One (app f a) (app g a)
  | arg {f a b} : One a b → One (app f a) (app f b)
  | ann {A X b} : One A X → One (lam A b) (lam X b)
  | body {A b c} : One b c → One (lam A b) (lam A c)
  | dom {A X B} : One A X → One (pi A B) (pi X B)
  | cod {A B C} : One B C → One (pi A B) (pi A C)

theorem One.red (s : One m n) : Red m n := by
  induction s with
  | beta => exact .beta
  | funPos _ i => exact .app i .refl
  | arg _ i => exact .app .refl i
  | ann _ i => exact .lam i .refl
  | body _ i => exact .lam .refl i
  | dom _ i => exact .pi i .refl
  | cod _ i => exact .pi .refl i

theorem iterate {G : Tm S → Prop} (step : ∀ {x y}, One x y → G x → G y)
    (r : Red m n) : G m → G n := by
  induction r generalizing G with
  | refl => exact id
  | trans _ _ i j => exact fun h => j step (i step h)
  | beta => exact step .beta
  | @app f g a b _ _ i j =>
    exact fun h => j (G := fun x => G (app g x)) (fun p => step (.arg p))
      (i (G := fun x => G (app x a)) (fun p => step (.funPos p)) h)
  | @lam A X b c _ _ i j =>
    exact fun h => j (G := fun x => G (lam X x)) (fun p => step (.body p))
      (i (G := fun x => G (lam x b)) (fun p => step (.ann p)) h)
  | @pi A X B C _ _ i j =>
    exact fun h => j (G := fun x => G (pi X x)) (fun p => step (.cod p))
      (i (G := fun x => G (pi x B)) (fun p => step (.dom p)) h)

abbrev Term := Tm Code
def e : Term := sort none
def erase (K : Term) := app (lam e e) K

def bind : List Term → Term → Term
  | [], x => x
  | A :: Γ, x => bind Γ (pi A x)

def telescope (Γ : List Term) (T : Term) := bind Γ (pi T e)
def sample (Γ : List Term) (T : Term) := erase (telescope Γ T)

variable {K L T U A : Term} {Γ : List Term} {p : Code}

theorem erases (K : Term) : One (erase K) e := One.beta (b := e)

theorem accept {k : Mode} (h : Has Ω k [] K e) : Has Ω k [] (erase K) e := by
  have w : Has Ω k [] e e := .ax trivial
  have g : Has Ω k [e] e e := .wk w w
  have f : Has Ω k [] (lam e e) (pi e e) := .abs g (.prod (u := none) w g trivial)
  exact Has.app f h

theorem argument (h : R Ω [] (erase K) T) : R Ω [] K e := by
  obtain ⟨_, _, f, a, _⟩ := Pair.appInv h
  obtain ⟨_, _, r, _, _⟩ := Repair.generation f
  obtain ⟨_, _, eq, d, _⟩ := r.pi_inv
  cases eq
  rw [d.fromSort] at a
  exact a

private theorem previous (h : R Ω (A :: Γ) T U) : ∃ p, R Ω Γ A (sort p) := by
  generalize eq : A :: Γ = Δ at h
  induction h with
  | ax => cases eq
  | start a | wk _ a => cases eq; exact ⟨_,a⟩
  | prod _ _ _ i _ | app _ _ i _ | abs _ _ _ i | reduce _ _ _ i => exact i eq
  | conv bad => cases bad

theorem close (h : R Ω Γ T e) : R Ω [] (bind Γ T) e := by
  induction Γ generalizing T with
  | nil => exact h
  | cons A Γ i =>
    obtain ⟨p,v⟩ := previous h
    exact i (T := pi A T) (.prod v h (t := none) (u := none) trivial)

theorem openBind (h : R Ω [] (bind Γ T) (sort p)) : ∃ q, R Ω Γ T (sort q) := by
  induction Γ generalizing T p with
  | nil => exact ⟨_,h⟩
  | cons A Γ i =>
    obtain ⟨_, d⟩ := i (T := pi A T) h
    obtain ⟨_,_,_,b,_⟩ := Pair.form d
    exact ⟨_,b⟩

theorem pack (h : R Ω Γ T (sort p)) : R Ω [] (sample Γ T) e := by
  have d : R Ω (T :: Γ) e e := ((valid h).extend h).sorts trivial
  exact accept (close (T := pi T e) (.prod h d (t := none) (u := none) trivial))

theorem unpack (h : R Ω [] (sample Γ T) e) : ∃ q, R Ω Γ T (sort q) := by
  obtain ⟨_, w⟩ := openBind (Γ := Γ) (T := pi T e) (p := none) (argument h)
  exact domain w

theorem move (Γ : List Term) (h : One T U) : One (telescope Γ T) (telescope Γ U) := by
  suffices ∀ (Δ : List Term) {x y}, One x y → One (bind Δ x) (bind Δ y) from
    this Γ (.dom h)
  intro Δ
  induction Δ with
  | nil => exact fun h => h
  | cons A _ i => exact fun h => i (x := pi A _) (y := pi A _) (.cod h)

def Ordinary := ∀ {K}, D Ω [] (erase K) e → R Ω [] (erase K) e
def Test := ∀ {K L}, R Ω [] (erase K) e → One K L → R Ω [] (erase L) e
def LastDomain := ∀ {Γ T U}, R Ω [] (sample Γ T) e → One T U → R Ω [] (sample Γ U) e

theorem necessary (h : EP Ω) : Ordinary :=
  fun d => Repair.exactSort (Repair.drop (h _ _ _ d))

theorem one (h : Ordinary) : Test :=
  fun d r => h (Subject.reduction (Subject.sound d) (.app .refl r.red))

theorem restrict (h : Test) : LastDomain := fun d r => h d (move _ r)

theorem preserve (h : LastDomain) : Preserve Ω := by
  intro Γ T U p d r
  exact unpack (iterate (G := fun x => R Ω [] (sample Γ x) e)
    (fun step v => h v step) r (pack d))

theorem criterion : EP Ω ↔ LastDomain :=
  ⟨fun h => restrict (one (necessary h)), fun h => sufficient (preserve h)⟩

end FrontierResearch.Erasing
