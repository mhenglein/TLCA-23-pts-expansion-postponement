import FrontierResearch.PredicateBinderExact

namespace FrontierResearch.PredicateBinder
open Tm Regular
open NormalTelescope (Rules)
open SingleChange (SomeSort)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {e q t : S} {A L X T I G c d m : Tm S} {l : Nat}
  {p₀ r h u w : Tm S}

variable {Q : Tm S → Prop} {G : Prop}

def Compare (P : Spec S) (e : S) (Q : Tm S → Prop) :=
  ∀ {p₀ I L}, PairData P e p₀ I L → Q p₀ → SomeSort P [] L

def Move (P : Spec S) (A X : Tm S) (Q : Tm S → Prop) :=
  ∀ {m T}, R P [A] m T → Q m → Recover P [X] m

def Plug (P : Spec S) (e : S) (Q : Tm S → Prop) :=
  ∀ {m T}, R P [request e] m T → Q m → Recover P [] (m.inst (actual e))

def Short (P : Spec S) (e : S) (Q : Tm S → Prop) :=
  ∀ {p₀ T}, R P [] p₀ (testTy e) → R P [old e] (sample e (var 0) p₀) T →
    Q p₀ → Recover P [new e] (sample e (var 0) p₀)

def Once (P : Spec S) (e : S) (Q : Tm S → Prop) :=
  ∀ {p₀ T}, R P [] p₀ (testTy e) → R P [request e] (once e (var 1) p₀) T →
    Q p₀ → Recover P [] ((once e (var 1) p₀).inst (actual e))

structure Tests (P : Spec S) (e : S) (Q : Tm S → Prop) (G : Prop) : Prop where
  bad : ¬ G ↔ Failure P e Q
  compare : G ↔ Compare P e Q
  short : G ↔ Short P e Q
  change : G ↔ Move P (old e) (new e) Q
  unary : G ↔ Move P (request e) (target e) Q
  supply : G ↔ Plug P e Q
  once : G ↔ Once P e Q

theorem tests (r : Rules P e) (bad : ¬ G → Failure P e Q)
    (frame : ∀ {p₀}, Q p₀ → Q (sample e (var 0) p₀) ∧ Q (once e (var 1) p₀))
    (move : G → Move P (old e) (new e) Q) (unary : G → Move P (request e) (target e) Q) :
    Tests P e Q G := by
  have plug : Move P (request e) (target e) Q → Plug P e Q := by
    intro h m T d q
    obtain ⟨_, u, _, v⟩ := h d q
    exact ⟨_, u.sub (Tm.single _), _, instantiate v (mono r).2.2.1⟩
  have short : Move P (old e) (new e) Q → Short P e Q :=
    fun h {_ _} _ d q => h d (frame q).1
  have once : Plug P e Q → Once P e Q := fun h {_ _} _ d q => h d (frame q).2
  have toSort : Short P e Q → Compare P e Q :=
    fun h {_ _ _} v q => (pointwise r v).1.2.mp (h v.typed (v.start r) q)
  have idSort : Once P e Q → Compare P e Q :=
    fun h {_ _ _} v q => v.afterId r (h v.typed (v.oldOnce r) q)
  have yes : G → Compare P e Q := toSort ∘ short ∘ move
  have no : Failure P e Q → ¬ Compare P e Q := by
    rintro ⟨_, _, _, d, q, l⟩ t
    exact TwoActual.noSort.mp l (t d q)
  have rev : Compare P e Q → G :=
    fun c => Classical.byContradiction fun h => no (bad h) c
  exact ⟨⟨bad, fun w t => no w (yes t)⟩, ⟨yes, rev⟩,
    ⟨short ∘ move, rev ∘ toSort⟩, ⟨move, rev ∘ toSort ∘ short⟩,
    ⟨unary, rev ∘ idSort ∘ once ∘ plug⟩, ⟨plug ∘ unary, rev ∘ idSort ∘ once⟩,
    ⟨once ∘ plug ∘ unary, rev ∘ idSort⟩⟩

end FrontierResearch.PredicateBinder
