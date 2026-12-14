import FrontierResearch.ActualIdentity

namespace FrontierResearch.ActualIdentity
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open NormalTelescope (Rules Tel Supply prod feed closed closeProd)
open NormalReturn (arr)
open SingleChange (SomeSort)
universe u
variable {S : Type u} {P : Spec S} {Γ Z Δ : List (Tm S)} {e p : S} {T m Y A f g E : Tm S}
  {σ : Nat → Tm S} {i : Nat}

theorem noLam (Z : List (Tm S)) (σ : Nat → Tm S) (f : NonLam m) :
    NonLam (feed Z σ m) := by
  cases Z with
  | nil => exact f
  | cons => intro _ _ h; cases h

/-- Both the identity redex and its contractum remain neutral as
    functions. Every surrounding argument is already normal. -/
theorem eitherFeed (d : Supply P Z Γ σ) {a b : Tm S}
    (f : NonLam a) (g : NonLam b) (t : ∀ {m}, Red a m → m = a ∨ m = b)
    (k : Red (feed Z σ a) m) : m = feed Z σ a ∨ m = feed Z σ b := by
  induction Z generalizing σ m with
  | nil => exact t k
  | cons A Z j =>
    obtain ⟨_, _, p, l, w⟩ := Root.fromApp k
    cases (d.nf 0 (Nat.zero_lt_succ _)).frozen l
    rcases w with rfl|⟨_, _, eq, _⟩
    · rcases j d.older p with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    · rcases j d.older p with rfl|rfl
      · exact (noLam _ _ f eq).elim
      · exact (noLam _ _ g eq).elim

theorem two (d : Supply P Z Γ σ) (n : NF Y)
    (k : Red (useAt Z Γ σ (ident Y)) m) :
    m = useAt Z Γ σ (ident Y) ∨ m = feed Z σ (uvar Γ) := by
  refine eitherFeed d (by intro _ _ h; cases h) (by intro _ _ h; cases h) ?_ k
  intro a l
  obtain ⟨_, _, p, j, t⟩ := Root.fromApp l
  cases (NF.lam n .var).frozen p
  cases NF.var.frozen j
  rcases t with h|⟨_, _, e, g⟩
  · exact .inl h
  · cases e
    cases (NF.var (i := Γ.length)).frozen g
    exact .inr rfl

theorem identOrigin (n : NF Y) (d : R P Γ (ident Y) T) : T = arr Y Y := by
  obtain ⟨_, _, p, g, _⟩ := Repair.generation d
  have eq := (n.ren _).frozen (Pair.varInv g .zero)
  cases eq
  exact (NF.pi n (n.ren _)).frozen p

theorem useOrigin (n : NF Y) (d : R P Γ (app (ident Y) (var i)) T) : Red Y T := by
  obtain ⟨_, _, a, _, k⟩ := Pair.appInv d
  cases identOrigin n a
  rwa [inst_ren_succ] at k

theorem afterSupply (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (n : NF E)
    (d : Supply P Z Γ σ) (k : Red (useAt Z Γ σ (ident (prod Z E))) m)
    (b : R P (Γ ++ [prod Z E]) m T) : Red (E.sub σ) T := by
  have y := closeProd r z x
  rcases two d (z.normalProd n) k with rfl|rfl
  · exact SingleChange.feeds Z σ (by
      intro X u
      rw [closed y]
      exact useOrigin (z.normalProd n) u) b
  · exact NormalTelescope.principalClosed y (uLookup y Γ []) b

theorem asVariable (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (d : Supply P Z Γ σ) (k : Red (useAt Z Γ σ (hvar Γ)) m)
    (b : R P (Γ ++ [prod Z E, arr (prod Z E) (prod Z E)]) m T) :
    Red (E.sub σ) T := by
  have n := d.normal (f := app (hvar Γ) (uvar Γ))
    (.app .var .var (by intro _ _ h; cases h)) (by intro _ _ h; cases h)
  cases n.1.frozen k
  have y := closeProd r z x
  refine SingleChange.feeds Z σ ?_ b
  intro X u
  rw [closed y]
  obtain ⟨_, _, p, _, l⟩ := Pair.appInv u
  obtain ⟨_, _, eq, _, a⟩ :=
    (Pair.varInv p (SingleChange.entry (SingleChange.arrow r y y) Γ _)).pi_inv
  cases eq
  have g := a.sub (Tm.single (uvar Γ))
  rw [← inst, inst_ren_succ] at g
  exact g.trans l

theorem transfer (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (d : Supply P Z Γ σ) (k : Red (E.sub σ) T)
    (b : R P (Γ ++ Δ) T (sort p)) : SomeSort P Γ (E.sub σ) :=
  SingleChange.dropOlder r (instanceSorted r z x d) (copyRed r z x σ) ⟨_, _, k, b⟩

end FrontierResearch.ActualIdentity
