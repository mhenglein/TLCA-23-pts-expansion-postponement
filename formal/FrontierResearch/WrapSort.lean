import FrontierResearch.WrapTransfer
import FrontierResearch.FamilyRoute
import FrontierResearch.Component

namespace FrontierResearch.WrapSort
open Tm Regular Spines Alternating Interval RuleRoute RuleColour BareResult
  FamilyRoute Barrier WrapTransfer
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {I : Bounds P}
  {T V X Y m f : Tm S} {p q r o : S} {xs : List (Tm S)}

def Quiet (P : Spec S) : Prop := ∀ ⦃p⦄, Path P p p true → Inert P p

/-- Requiring agreement only at this particular term is enough.
    Neither class is assumed to know expansion postponement. -/
def Check (I : Bounds P) (o : S) : Prop :=
  ∀ {Γ T V p r xs}, Path P p p true → Inert P p → Path P p r false →
    R P Γ T (sort p) → R P Γ V (sort r) → Bare T → Bare V → NeutralImage.ToPi T →
    Spine P (Hi I) Γ T xs V →
    Hi I (ret o V :: Γ) (wrap o 0 (sh T) (push xs)) (ret o (sh T)) →
    Lo I (ret o V :: Γ) (wrap o 0 (sh T) (push xs)) (ret o (sh T))

theorem necessary (k : Tight I) (ep : EP P) : Check I o := by
  intro Γ T V p r xs _ _ _ _ _ _ _ _ _ h
  have a := k.exactly.2 h
  refine k.exactly.1 ⟨a.1, a.2.1, ?_⟩
  intro Δ ρ w args U path
  exact (Spines.necessary ep).reflect a.1 w (path.mono (fun b => (k.exactly.2 b).1))

/-- Ending a list at an arbitrary convertible type need not give a
    sorting of that very type. A sorted representative is sufficient. -/
theorem finish (h : AtSort P Γ T p) (s : Spine P (Hi I) Γ T xs V) :
    ∃ r, Path P p r false ∧ AtSort P Γ V r := by
  induction s generalizing p with
  | nil c =>
    obtain ⟨_, w, d⟩ := h
    exact ⟨_, .nil, _, c.symm.trans w, d⟩
  | cons c _ d _ _ ih =>
    obtain ⟨_, _, a, _, b⟩ := Barrier.advance h c d
    obtain ⟨_, x, z⟩ := ih b
    exact ⟨_, (Path.cod .nil a).append x, z⟩

private theorem ending (s : Spine P (Hi I) Γ T xs V) (c : Conv V Y) :
    Spine P (Hi I) Γ T xs Y := by
  induction s with
  | nil a => exact .nil (a.trans c)
  | cons a b d e _ ih => exact .cons a b d e (ih c)

private theorem actual (s : D P Γ T (sort p)) (u : Hi I Γ m X)
    (k : Tight I) (c : Conv X T) : Hi I Γ m T := by
  obtain ⟨d, _, z⟩ := k.exactly.2 u
  exact I.bound ⟨.conv rfl d s c, ⟨_,s⟩, z.change c⟩

theorem exclude (k : Tight I) (test : Check I o)
    (ax : P.ax o q) (w : P.rule q o o) (cover : ∀ ⦃r⦄, Reach P p r → P.rule r o o)
    (odd : Path P p p true) (inert : Inert P p) : ¬ Live I p := by
  rintro ⟨⟨Γ,m,T⟩, ⟨u,no⟩, X,c,d⟩
  have a := k.exactly.2 u
  apply no
  refine k.exactly.1 ⟨a.1,a.2.1,?_⟩
  intro Δ ρ h args V s
  have g := h.ordinary d
  have b := FamilyRoute.bare g inert
  have t := b.restore h.valid g
  have e := convRen c ρ
  have m1 := actual g (mapHi k u h) k e
  have s1 := s.change e.symm
  obtain ⟨r, z, Y, l, j⟩ := finish (I := I) ⟨_, .red .refl, g⟩ s1
  have reach : Reach P p r := ⟨_, z⟩
  have v := FamilyRoute.bare j (fun _ u no => inert (reach.trans u) no)
  have y := v.restore h.valid j
  have rule := cover (Reach.refl P p)
  have next := cover reach
  have s2 := ending s1 l
  apply Classical.byContradiction
  intro bad
  have bad1 : ¬ Root.Handles P Δ (feed (m.ren ρ) args) Y :=
    fun r => bad (fun {_} h => changeH r l.symm h)
  have gap : Gap I ⟨Δ, m.ren ρ, X.ren ρ⟩ :=
    ⟨m1, fun lo => bad1 ((I.pass lo).2.2.here h.valid s2)⟩
  have prod : NeutralImage.ToPi (X.ren ρ) := Classical.byContradiction
    fun no => FreshDomain.stop no (FreshSpine.tight k gap)
  have counter := detect k t y b ax rule next w m1 s2 bad1
  exact counter.2 (test odd inert z t y b v prod s2 counter.1)

end FrontierResearch.WrapSort
