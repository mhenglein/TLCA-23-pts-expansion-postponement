import FrontierResearch.BlockedCalls.Contact

namespace FrontierResearch.BlockedCalls
open Tm TwinStream HeadFrame
open WrappedCalls.Supply WrappedCalls.Projection WrappedCalls.Descent WrappedCalls.Checks
open Loop (Term arr s)
open Delay (P)

def supplier : Term := lam s (lam (arr (arr (var 0) (var 0)) s) (app (var 0) (ident (var 1))))
def callBody : Term := app (app (var 2) (var 0)) s
def receiver : Term := lam s (lam DemandTest.dom
  (pi (arr (arr (var 1) s) s) (app (var 0) (lam (var 2) callBody))))
def sample (Y : Term) := app (app supplier Y) (app receiver base)

theorem typedSamples : R P [] (sample base) s ∧ R P [] (sample expanded) s :=
  ⟨Certify.certificate (k := 25) rfl,Certify.certificate (k := 25) rfl⟩

private def output : Term := pi (arr (arr base s) s) (app (var 0) (lam base callBody))

private theorem beforeBase :
    Head (sample base) (app (lam (arr base base) output) (ident base)) :=
  .cons (.left .root) (.cons .root (.cons (.left .root) .nil))

private theorem beforeExpanded :
    Head (sample expanded) (app (lam (arr base base) output) (ident expanded)) :=
  .cons (.left .root) (.cons .root (.cons (.left .root) .nil))

/-- Both sites in the closed input. The two older parameters
    are X and u, with a product binder k more recent than both. -/
theorem positions (Y : Term) :
    ¬ IdCheck (sample Y) ∧
    ∃ μ σ, Position μ (var 2) callBody initial (sample Y) ∧
      μ 1 = true ∧ Contact 2 0 callBody ∧ ¬ Ready (var 2 : Term) ∧
      Fixed μ σ ∧ σ 1 = ident Y ∧ Ready ((var 2).sub σ) := by
  constructor
  · intro h
    let δ := mark true (mark true initial)
    have r : Position δ (var 1) (var 0) initial (sample Y) :=
      .inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))))))
    let σ := fun i => if i = 1 then base else var i
    have k : Fixed δ σ := by
      intro i e
      by_cases u : i = 1
      · subst i; cases e
      exact ⟨i,if_neg u⟩
    obtain ⟨_,_,q⟩ := h _ _ r σ k ⟨_,_,.nil⟩
    cases q with | cons z _ => cases z
  let μ := mark false (mark true (mark true initial))
  let σ := fun i => if i = 1 then ident Y else if i = 2 then base else var i
  refine ⟨μ,σ,.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr
    (.inl ⟨rfl,rfl,rfl⟩)))))))),rfl,.here,?_,?_,rfl,⟨_,_,.nil⟩⟩
  · rintro ⟨_,_,q⟩
    cases q with | cons z _ => cases z
  intro i e
  by_cases u : i = 1
  · subst i; cases e
  by_cases v : i = 2
  · subst i; cases e
  exact ⟨i,by simp [σ,u,v]⟩

def OnlyBase (m : Term) :=
  Move false base m ∧ (∀ X, Move false X m → X = base) ∧ (∀ X, ¬ Move false X base)

private theorem justOne {m Y : Term} (p : Head m (ex Y))
    (no : ∀ X, ¬ Select false X Y) : OnlyBase m := by
  refine ⟨⟨_,_,p,.inr (.inr (.inl ⟨rfl,.inr ⟨_,.here,by intro e; cases e⟩⟩))⟩,?_,
    (WrappedCalls.Loop.stops false 0).2.2⟩
  rintro X ⟨_,_,q,w⟩
  rw [same q p rfl rfl] at w
  simp only [ex,base,arr,s,ident,ren,Select,or_false,false_or] at w
  rcases w with w|w|w
  · exact w.1
  · rcases w.2 with h|⟨_,h,_⟩ <;> cases h
  exact (no _ w).elim

private theorem clearSample {m A B : Term}
    (s : Silent m (app (lam (arr base base) output) (ident (pi A B)))) :
    Acc Blocked m := by
  constructor
  intro Y w
  obtain ⟨_,_,_,j,k,_⟩ := s.need w.1.need
  cases j with
  | nil =>
    cases k with
    | root =>
      constructor
      rintro X ⟨e,_⟩
      obtain ⟨_,_,_,p,_,_⟩ := e.need
      cases p with | cons g _ => cases g | nil => contradiction
    | left t => cases t
  | cons z j =>
    cases z with
    | left t => cases t
    | root => cases j with | cons e _ => cases e | nil => cases k

theorem sameSample :
    Active base (sample base) ∧ Move true base (sample base) ∧
    OnlyBase (sample base) ∧ Acc Blocked (sample base) := by
  have p : Head (sample base) (ex base) := beforeBase.trans (.cons .root .nil)
  refine ⟨⟨⟨_,_,.nil⟩,_,_,beforeBase,.root (Hit.may (.cod (.right (.body .here)))),_,_,.nil⟩,
    ⟨_,_,p,.inr (.inr (.inl ⟨rfl,.inr ⟨_,.here,fun _ =>
      ⟨id,⟨id,fun _ => rfl⟩,.nil⟩⟩⟩))⟩,
    justOne p (fun _ h => Or.elim h id id),?_⟩
  have s : Silent (sample base) (app (lam (arr base base) output) (ident base)) := by
    refine .cons (.left .root) (by intro _ e; cases e) (.cons .root (by intro _ e; cases e)
      (.cons (.left .root) (by intro _ e; cases e) .nil))
  exact clearSample s

theorem differentSample :
    Mismatch expanded (sample expanded) ∧ ¬ Via base (sample expanded) ∧
    OnlyBase (sample expanded) ∧ Acc Blocked (sample expanded) := by
  have p : Head (sample expanded) (ex expanded) := beforeExpanded.trans (.cons .root .nil)
  refine ⟨⟨⟨_,_,.nil⟩,_,_,_,_,_,_,beforeExpanded,.root,⟨_,_,.nil⟩,.cod (.right (.body .here)),
    .nil,⟨_,_,.nil⟩,?_⟩,?_,justOne p ?_,?_⟩
  · intro A B C F h k ρ e
    cases h with | cons g _ => cases g | nil =>
      cases k with | cons g _ => cases g | nil => cases e
  · rintro ⟨Y,⟨_,_,k,w⟩,u⟩
    exact conversionOnly.2.2.2 ⟨Y,⟨_,_,suffix p k,w⟩,u⟩
  · intro X w
    simp only [expanded,s,ident,Select,or_false,false_or] at w
    rcases w.2 with h|⟨_,h,_⟩ <;> cases h
  have s : Silent (sample expanded) (app (lam (arr base base) output) (ident expanded)) := by
    refine .cons (.left .root) (by intro _ e; cases e) (.cons .root (by intro _ e; cases e)
      (.cons (.left .root) (by intro _ e; cases e) .nil))
  exact clearSample s

end FrontierResearch.BlockedCalls
