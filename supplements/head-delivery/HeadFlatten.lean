import HeadGenerate

/-! To evaluate one beta step without external subject reduction, the
operator returns a program. The outer program first delivers the application.
The inner program then delivers the substituted body. -/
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

open NeutralReflect (Covered)

theorem giveRed (e : S) (x : Red A B) (u : Red m n) :
    Red (give e A m) (give e B n) :=
  .lam (.pi x .refl) (.lam (.pi (x.ren _) .refl)
    (.app .refl ((u.ren Nat.succ).ren _)))

theorem straight {d : Tm S} (r : Rules P e) (x : R P Γ X (sort e))
    (h : R P Γ d (ask e X M)) :
    R P Γ (bind X d (sh X) (var 0)) X := by
  have t := bindType r x h (.wk x x) (.start x)
  rwa [inst_ren_succ] at t

theorem straightHead {d : Tm S} (h : Delivers (d.sub σ) f) (X : Tm S) :
    Head ((bind X d (sh X) (var 0)).sub σ) f :=
  bindHead h _ _ _

theorem flatten (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (h : Program P e Γ f (ask e T m)) (b : Head f (give e T m))
    (x : D P Γ T (sort s)) (y : D P Γ m T) : Program P e Γ m T := by
  have v : Valid P .only Γ := by obtain ⟨_, _, k⟩ := c; exact k.valid
  obtain ⟨w₀, Δ₀, loc⟩ := context r test v
  obtain ⟨w₁, ρ, X, k, t⟩ := Represents.atSort (represent r test x) loc
  have ctx := loc.moveTo k
  obtain ⟨w₂, κ, N, l, a⟩ := Represents.castTo (represent r test y) r test ctx t x (.red .refl)
  have z := ctx.moveTo l
  have g := t.shift ctx l
  have form := askSort r g.typed a.typed
  have n := askNF e g.nf a.nf
  have j := giveType r g.typed a.typed
  have u := giveNF e g.nf a.nf
  have supply := z.supply v
  obtain ⟨_, τ, U, _, w, ad, du, nu, op, no, eq, dl⟩ := h
  let X' := X.ren (raised (move Δ₀ ρ) κ)
  have eq' : Conv (U.sub τ)
      ((ask e (ask e X' N) (give e X' N)).sub (lifted (move (move Δ₀ ρ) κ) w₂.sub)) := by
    rw [askSub, askSub, giveSub]
    exact eq.trans (askConv e (.symm (.red (askRed e g.red a.red)))
      ((Conv.red b.red).trans (.symm (.red (giveRed e g.red a.red)))))
  obtain ⟨_, _, f', ny, dy, vs, ty, nf, nl, p⟩ :=
    cast r test c w ad du nu op no z.tel supply (askSort r form j) (askNF e n u) eq'
  rw [sh, askRen] at ty
  have body := straight r (.wk form dy) ty
  have branch := bindNF (n.ren Nat.succ) nf nl ((n.ren Nat.succ).ren Nat.succ) (show NF (var 0 : Tm S) from .var)
  refine ⟨_, _, _, _, z.tel.cons ny dy, vs, .wk form dy, n.ren _, body, branch.1, ?_, ?_⟩
  · rw [sub_ren, askSub]
    exact .red (askRed e g.red a.red)
  · exact (giveDelivers e T m).before ((straightHead (dl.before p) _).trans b)

end FrontierResearch.HeadDelivery
