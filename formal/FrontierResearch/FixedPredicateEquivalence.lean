import FrontierResearch.FixedPredicateOnce

namespace FrontierResearch.FixedPredicate
open Tm Regular
open NormalTelescope (Rules)
open SingleChange (SomeSort Trial)
open ClosedReturn (identity Lost)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {A C Y T G g c d m : Tm S} {l : Nat}

def SupplyId (P : Spec S) (e : S) :=
  ∀ {m T}, R P [requestTy e] m T → Recover P [] (m.inst (fixedArg e))

def UnaryProducts (P : Spec S) (e : S) :=
  ∀ {m}, R P [] (pi (requestTy e) m) (sort e) → SomeSort P [] (dev (pi (requestTy e) m))

def UnaryCalls (P : Spec S) (e : S) :=
  ∀ {m}, R P [] (call e m) (sort e) → SomeSort P [] (dev (call e m))

def Witness (P : Spec S) (e : S) :=
  ∃ A Y C, Frame P e A Y C ∧ Lost P [Y] C ∧
    R P [requestTy e] (once e A Y C (var 2)) (onceTy e A Y C) ∧
    (¬ Recover P [fixedTy e] (once e A Y C (var 2))) ∧
    (¬ Recover P [] ((once e A Y C (var 2)).inst (fixedArg e))) ∧
    UnaryLoss P e (body e A Y C)

theorem witness (r : Rules P e) (t : Trial P e) : Witness P e := by
  obtain ⟨_, _, _, v, l⟩ := source r t
  have d := TwoActual.noSort.mp l
  obtain ⟨s, x⟩ := unary r v
  exact ⟨_, _, _, v, l, oldOnce r v, fun g => d (s.2.mp g), fun g => d (x.2.mp g),
    unaryLoss r v l⟩

theorem Witness.impossible (w : Witness P e) :
    ¬ (Move P (requestTy e) (fixedTy e) ∨ SupplyId P e ∨ UnaryProducts P e ∨ UnaryCalls P e) := by
  obtain ⟨_, _, _, _, _, y, c, d, l⟩ := w
  rintro (h|h|h|h)
  · exact c (h y)
  · exact d (h y)
  · exact TwoActual.noSort.mp l.productDev (h l.product)
  · exact TwoActual.noSort.mp l.callDev (h l.callTyped)

theorem unaryTest (r : Rules P e) (ep : EP P) : Move P (requestTy e) (fixedTy e) :=
  fun d => ContextStep.necessary ep (mono r).1 (mono r).2.1 (monoStep e).red d

theorem supplyId (r : Rules P e) (ep : EP P) : SupplyId P e := by
  intro m T d
  obtain ⟨_, u, _, v⟩ := unaryTest r ep d
  exact ⟨_, u.sub (single _), _, instantiate v (mono r).2.2.1⟩

structure Tests (P : Spec S) (e : S) (G : Prop) : Prop where
  shaped : ¬ G ↔ Failure P e
  identity : ¬ G ↔ Witness P e
  short : G ↔ Move P (simpleOld e) (simple e)
  change : G ↔ Move P (old e) (new e)
  supply : G ↔ Plug P e
  product : G ↔ Products P e
  call : G ↔ Calls P e
  monoChange : G ↔ Move P (requestTy e) (fixedTy e)
  monoSupply : G ↔ SupplyId P e
  monoProduct : G ↔ UnaryProducts P e
  monoCall : G ↔ UnaryCalls P e

end FrontierResearch.FixedPredicate
