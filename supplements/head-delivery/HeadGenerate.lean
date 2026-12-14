import HeadTree

/-! Ask the program for the first product e → m and take its first
return. The term m is unchanged, including its redexes and annotations. -/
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

open NeutralReflect (Covered Tree Generated instanceGenerated generatedWN)
variable {d : Tm S}

theorem deliver (r : Rules P e) (z : Tel P Z)
    (k : P.ax s t) (g : R P Z d (ask e (sort s) M)) (n : NF d) (l : NonLam d)
    (p : Delivers (d.sub σ) m) :
    ∃ E, NF E ∧ R P Z E (sort e) ∧ Head (E.sub σ) (pi (sort e) (sh m)) := by
  have a := z.valid.sorts k
  have y := (z.valid.extend a).sorts r.ax
  have b : R P (sort s :: Z) (pi (sort e) (var 1)) (sort e) :=
    .prod y (.wk (.start a) y) (r.left _)
  have h := bindType r a g y b
  refine ⟨_, (bindNF .sort n l .sort (.pi .sort .var)).1, h, ?_⟩
  rw [bindSub]
  exact bindHead p (sort s) (sort e) (pi (sort e) (var 1))

theorem Program.generate (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (k : P.ax s t) (j : D P Γ m (sort s)) (h : Program P e Γ m (sort s)) :
    Generated P Γ m := by
  have u : Valid P .only Γ := by obtain ⟨_, _, a⟩ := c; exact a.valid
  obtain ⟨_, _, loc⟩ := context r test u
  obtain ⟨_, _, M, a, x⟩ := Represents.atSort (represent r test j) loc
  have b := loc.moveTo a
  have v := b.supply u
  obtain ⟨_, _, d, ny, y, w, g, n, l, p⟩ :=
    h.move r test c b.tel v (b.tel.valid.sorts k) .sort x.typed x.nf .refl x.red
  have z := b.tel.cons ny y
  obtain ⟨E, nf, et, step⟩ := deliver r z k g n l p
  have i := instanceGenerated r z et nf w
  have t := transport (Subject.sound et) (w.ordinary z)
  have q := i.follow step (a := sort e) .sort (Subject.sound (u.sorts r.ax)) t
  rwa [sh, inst_ren_succ] at q

theorem treeGenerated (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (n : Tree m) (d : D P Γ m (sort s)) : Generated P Γ m := by
  cases n with
  | nf h => exact generatedWN (c.answer r test h d).sort ⟨_, .refl, h⟩
  | app i j =>
    cases Uniqueness.view d with
    | app a b l =>
      rcases regular a with ⟨_, w⟩ | ⟨_, y⟩
      · cases w
      obtain ⟨_, u⟩ := codomain y
      have t := Subject.reduction (instantiate u b) (NF.sort.down l)
      obtain ⟨_, k⟩ := hasAxiom t
      exact (tree r test c (.app i j) d t).generate r test c k d

end FrontierResearch.HeadDelivery
