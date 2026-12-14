import HeadProgram

/-! The tree construction. A normal representation of the ordinary
judgment controls the types. The two programs transmit the exact operands. -/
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

open NeutralReflect (Covered Tree)
variable {d g : Tm S}

theorem merge (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (z : Tel P Z) (v : Supply P Z Γ σ)
    (x : R P Z X (sort s)) (y : R P (X :: Z) Y (sort t)) (rule : P.rule s t o)
    (j : R P Z F (pi X Y)) (l : R P Z M X)
    (nx : NF X) (ny : NF Y) (nf : NF F) (uf : NonLam F) (nm : NF M) (um : NonLam M)
    (b : Red ((Y.inst M).sub σ) T) (w : Red (F.sub σ) f) (p : Red (M.sub σ) a)
    (u : Red ((pi X Y).sub σ) (pi A B)) (q : Red (X.sub σ) A)
    (left : Program P e Γ f (pi A B)) (right : Program P e Γ a A) :
    Program P e Γ (app f a) T := by
  obtain ⟨L, g, h, nl, dl, v', op, no, ho, i⟩ :=
    left.move r test c z v (.prod x y rule) (.pi nx ny) j nf u w
  have l' := Has.wk l dl
  have z' := z.cons nl dl
  obtain ⟨K, d, k, nk, dk, v'', arg, na, ha, j'⟩ :=
    right.move r test c z' v' (.wk x dl) (nx.ren _) l' (nm.ren _)
      (by rw [sub_ren]; exact q) (by rw [sub_ren]; exact p)
  have funTy := Has.wk op dk
  rw [askRen] at funTy
  have form := below (below y dl) dk
  have t := Has.wk (Has.wk j dl) dk
  have s := Has.wk l' dk
  have use := Has.wk (Has.wk x dl) dk
  refine together r (z'.cons nk dk) v'' use form rule t s
    ((nx.ren _).ren _) ((ny.ren _).ren _) ((nf.ren _).ren _) (NonLam.ren (NonLam.ren uf _) _)
    ((nm.ren _).ren _) (NonLam.ren (NonLam.ren um _) _) funTy arg
    (no.ren _) (NonLam.ren ho _) na ha ?_ j' ?_ ?_ ?_
  · rw [sub_ren]; exact i
  · rw [← ren_inst, ← ren_inst, sub_ren, sub_ren]; exact b
  · rw [sub_ren, sub_ren]; exact w
  · rw [sub_ren, sub_ren]; exact p

theorem application (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (x : D P Γ A (sort s)) (y : D P (A :: Γ) B (sort t)) (rule : P.rule s t o)
    (j : D P Γ f (pi A B)) (l : D P Γ a A)
    (left : Program P e Γ f (pi A B)) (right : Program P e Γ a A) :
    Program P e Γ (app f a) (B.inst a) := by
  have validΓ : Valid P .only Γ := by obtain ⟨_, _, u⟩ := c; exact u.valid
  obtain ⟨_, _, d⟩ := context r test validΓ
  obtain ⟨_, _, X, Y, h, i, u⟩ := representsPair (represent r test x) (represent r test y) d
  have ctx := d.moveTo h
  obtain ⟨_, _, F, b, z⟩ :=
    Represents.castTo (represent r test j) r test ctx (i.product u rule) (.prod x y rule) (.red .refl)
  have ctx' := ctx.moveTo b
  have x' := i.shift ctx b
  have y' := u.shift (ctx.more i) b
  rw [move] at y'
  obtain ⟨_, _, M, k, q⟩ :=
    Represents.castTo (represent r test l) r test ctx' x' x (.red .refl)
  have final := ctx'.moveTo k
  have ff := z.shift ctx' k
  have xx := x'.shift ctx' k
  have yy := y'.shift (ctx'.more x') k
  rw [move] at yy
  exact merge r test c final.tel (final.supply validΓ) xx.typed yy.typed rule
    ff.typed q.typed xx.nf yy.nf ff.nf ff.head q.nf q.head (yy.instantiateArg q).red
    ff.red q.red (xx.product yy rule).red xx.red left right

theorem tree (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (n : Tree m) (d : D P Γ m T) (t : D P Γ T (sort s)) :
    Program P e Γ m T := by
  induction n generalizing T s with
  | nf u => exact leaf r test c u d t
  | app _ _ i j =>
    cases Uniqueness.view d with
    | app a b eq =>
      rcases regular a with ⟨_, l⟩ | ⟨_, p⟩
      · cases l
      cases Uniqueness.view p with
      | prod x y rule _ =>
        exact (application r test c x y rule a b (i a p) (j b x)).change eq

end FrontierResearch.HeadDelivery
