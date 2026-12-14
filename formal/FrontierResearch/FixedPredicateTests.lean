import FrontierResearch.FixedPredicateEquivalence

namespace FrontierResearch.FixedPredicate
open Tm Regular
open NormalTelescope (Rules system)
open SingleChange (Trial)
universe u
variable {S : Type u} {P : Spec S} {e t : S} {I G f g b a d : Tm S} {k : Nat}

theorem tests {G : Prop} (r : Rules P e) (ok : G → EP P) (bad : ¬ G → Trial P e) :
    Tests P e G := by
  have a : ¬ G ↔ Failure P e := ⟨fun h => force r (bad h), fun w t => w.notEP r (ok t)⟩
  have b : ¬ G ↔ Witness P e := ⟨fun h => witness r (bad h),
    fun w t => w.impossible (.inl (unaryTest r (ok t)))⟩
  have yes {Q : Prop} (f : EP P → Q) (g : Failure P e → ¬ Q) : G ↔ Q :=
    ⟨fun t => f (ok t), fun t => Classical.byContradiction fun k => g (a.mp k) t⟩
  have idYes {Q : Prop} (f : EP P → Q) (g : Witness P e → ¬ Q) : G ↔ Q :=
    ⟨fun t => f (ok t), fun t => Classical.byContradiction fun k => g (b.mp k) t⟩
  exact ⟨a, b,
    yes (shortTest r) (fun w h => w.impossible (.inl h)),
    yes (changeTest r) (fun w h => w.impossible (.inr (.inl h))),
    yes (fun ep => Move.plug r (changeTest r ep))
      (fun w h => w.impossible (.inr (.inr (.inl h)))),
    yes (fun ep {_} d => ActualIdentity.firstDev ep d)
      (fun w h => w.impossible (.inr (.inr (.inr (.inl h))))),
    yes (fun ep {_} d => ActualIdentity.firstDev ep d)
      (fun w h => w.impossible (.inr (.inr (.inr (.inr h))))),
    idYes (unaryTest r) (fun w h => w.impossible (.inl h)),
    idYes (supplyId r) (fun w h => w.impossible (.inr (.inl h))),
    idYes (fun ep {_} d => ActualIdentity.firstDev ep d)
      (fun w h => w.impossible (.inr (.inr (.inl h)))),
    idYes (fun ep {_} d => ActualIdentity.firstDev ep d)
      (fun w h => w.impossible (.inr (.inr (.inr h))))⟩

theorem universal : Tests system none (∀ (I : Type u) (Q : Spec I), EP Q) :=
  tests NormalTelescope.rules NormalTelescope.systemEP SingleChange.closedUniversal.mp

theorem single : Tests Delay.P () (EP Delay.P) :=
  tests NormalTelescope.starRules id SingleChange.closedSingle.mp

end FrontierResearch.FixedPredicate
