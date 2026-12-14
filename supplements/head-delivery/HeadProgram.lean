import HeadApply

/-! A program may use its own normal telescope. The visible interface
to another telescope is conversion of the specialized assignment. -/
namespace FrontierResearch.HeadDelivery
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open NormalTelescope
open NormalReturn (arr arrRen)
open ContextStep (sh)
open TwinStream (Head)
variable {e p q o : S} {Z : List (Tm S)} {w v w' : Params P}
  {M N F L Q K : Tm S}

open NeutralReflect (Covered more)
variable {d g : Tm S}

def Program (P : Spec S) (e : S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ Z σ U d, Tel P Z ∧ Supply P Z Γ σ ∧ R P Z U (sort e) ∧ NF U ∧
    R P Z d U ∧ NF d ∧ Conv (U.sub σ) (ask e T m) ∧ Delivers (d.sub σ) m

theorem Program.change (h : Program P e Γ m T) (l : Conv T U) : Program P e Γ m U := by
  obtain ⟨_, _, _, _, z, a, t, n, x, u, k, p⟩ := h
  exact ⟨_, _, _, _, z, a, t, n, x, u, k.trans (askConv e l (.red .refl)), p⟩

theorem Program.move (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (h : Program P e Γ m T) (z : Tel P Z) (a : Supply P Z Γ σ)
    (x : R P Z X (sort s)) (v : NF X) (y : R P Z M X) (n : NF M)
    (l : Red (X.sub σ) T) (u : Red (M.sub σ) m) :
    ∃ Y q g, NF Y ∧ R P Z Y (sort e) ∧ Supply P (Y :: Z) Γ (add q σ) ∧
      R P (Y :: Z) g (ask e (sh X) (sh M)) ∧ NF g ∧ NonLam g ∧
      Delivers (g.sub (add q σ)) m := by
  obtain ⟨_, τ, U, _, w, b, j, i, k, p, t, f⟩ := h
  have eq : Conv (U.sub τ) ((ask e X M).sub σ) := by
    rw [askSub]
    exact t.trans (.symm (.red (askRed e l u)))
  obtain ⟨_, _, _, ny, dy, s, g, nf, nl, q⟩ :=
    cast r test c w b j i k p z a (askSort r x y) (askNF e v n) eq
  rw [sh, askRen] at g
  exact ⟨_, _, _, ny, dy, s, g, nf, nl, f.before q⟩

theorem leaf (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (u : NF m) (d : D P Γ m T) (y : D P Γ T (sort s)) : Program P e Γ m T := by
  have v : Valid P .only Γ := by obtain ⟨_, _, w⟩ := c; exact w.valid
  obtain ⟨_, _, i⟩ := context r test v
  obtain ⟨_, _, X, h, x⟩ := Represents.atSort (represent r test y) i
  have l := i.moveTo h
  have w := l.supply v
  obtain ⟨U, j, k⟩ := (c.answer r test u d).matched
  have z := more w u j (k.trans (.symm (.red x.red)))
  have p := Has.wk x.typed x.typed
  have m0 := Has.start x.typed
  refine ⟨_, _, _, _, l.tel.cons x.nf x.typed, z, askSort r p m0,
    askNF e (x.nf.ren _) .var, giveType r p m0, giveNF e (x.nf.ren _) .var, ?_, ?_⟩
  · rw [askSub, sub_ren]
    exact .red (askRed e x.red .refl)
  · rw [giveSub]
    exact giveDelivers e _ m

theorem together (r : Rules P e) (z : Tel P Z) (v : Supply P Z Γ σ)
    (x : R P Z X (sort s)) (y : R P (X :: Z) Y (sort t)) (rule : P.rule s t o)
    (j : R P Z F (pi X Y)) (l : R P Z M X)
    (nx : NF X) (ny : NF Y) (nf : NF F) (uf : NonLam F) (nm : NF M) (um : NonLam M)
    (k : R P Z g (ask e (pi X Y) F)) (h : R P Z d (ask e X M))
    (ng : NF g) (ug : NonLam g) (nd : NF d) (ud : NonLam d)
    (i : Delivers (g.sub σ) f) (q : Delivers (d.sub σ) a)
    (b : Red ((Y.inst M).sub σ) T) (w : Red (F.sub σ) f) (p : Red (M.sub σ) a) :
    Program P e Γ (app f a) T := by
  have ret := instantiate y l
  have app := Has.app j l
  refine ⟨_, _, _, _, z, v, askSort r ret app, askNF e (ny.inst nm um) (.app nf nm uf),
    combineType r x y rule l k h, (combineNF e nx ny nm um ng ug nd ud).1, ?_,
    combineHead e X Y M i q⟩
  rw [askSub]
  exact .red (askRed e b (.app w p))

end FrontierResearch.HeadDelivery
