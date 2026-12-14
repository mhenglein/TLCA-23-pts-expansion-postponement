import FrontierResearch.SupplyReturnTranslate

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalReturn (one up marked markedRed markedRen markedSub)

theorem plain (i : Nat) (m : Tm S) : tr i (fun _ => false) var m = m := by
  have h : up (fun _ => false) = fun _ => false := by funext j; cases j <;> rfl
  have e : lift (var : Nat → Tm S) = var := by funext j; cases j <;> rfl
  have none (f : Tm S) : marked (fun _ => false) f = false := by
    induction f with
    | app _ _ x _ => exact x
    | _ => rfl
  induction m with
  | var | sort => rfl
  | lam _ _ x y | pi _ _ x y => simp only [tr, walk, h, e, x, y]
  | app _ _ x y => simp only [tr, walk, none, off, x, y]

theorem beneath (i : Nat) (a m : Tm S) : tr i one (single a) (sh m) = m := by
  rw [weaken]
  exact plain _ _

/-- A single action survives further substitution and reductions.
    A fresh mark may be enabled by that substitution. -/
def Law (i : Nat) (S : Type u) :=
  ∀ {p q : Bool} {ε : Nat → Tm S} {f g a c : Tm S}, (p = true → q = true) →
    Red (f.sub ε) g → Red (a.sub ε) c → Red ((fire i p f a).sub ε) (fire i q g c)

theorem Law.subst (h : Law i S) (m : Tm S)
    (keep : ∀ j, k j = true → marked l (δ j) = true)
    (args : ∀ j, Red ((σ j).sub ε) (tr i l τ (δ j))) :
    Red ((tr i k σ m).sub ε) (tr i l τ (m.sub δ)) := by
  induction m generalizing k l σ τ δ ε with
  | var j => exact args j
  | sort => exact .refl
  | app f a x y =>
    exact h (fun e => markedSub e keep) (x keep args) (y keep args)
  | lam _ _ x y | pi _ _ x y =>
    have t : ∀ n, up k n = true → marked (up l) (lift δ n) = true := by
      rintro (_ | n) z
      · cases z
      · rw [lift, ← markedRen (δ n) (k := l) (l := up l) (ρ := Nat.succ) (fun _ => rfl)]
        exact keep n z
    have w : ∀ n, Red ((lift σ n).sub (lift ε)) (tr i (up l) (lift τ) (lift δ n)) := by
      rintro (_ | n)
      · exact .refl
      · rw [lift, sub_ren_succ, lift]
        exact ((args n).ren Nat.succ).trans (by rw [← shift]; exact .refl)
    first | exact .lam (x keep args) (y t w) | exact .pi (x keep args) (y t w)

theorem Law.plug (h : Law i S) (k : Nat → Bool) (σ : Nat → Tm S) (B a : Tm S) :
    Red ((tr i (up k) (lift σ) B).inst (tr i k σ a)) (tr i k σ (B.inst a)) := by
  apply h.subst
  · rintro (_ | j) z
    · cases z
    · exact z
  · rintro (_ | j)
    · exact .refl
    · change Red (((σ j).ren Nat.succ).inst _) (σ j)
      rw [inst_ren_succ]; exact .refl

theorem Law.map (h : Law i S) {p q : Bool} (keep : p = true → q = true)
    (x : Red f g) (y : Red a c) : Red (fire i p f a) (fire i q g c) := by
  have t := h keep (ε := var) (f := f) (a := a) (g := g) (c := c)
    (by rw [sub_id]; exact x) (by rw [sub_id]; exact y)
  rwa [sub_id] at t

theorem Law.reduce (h : Law i S) (k : Nat → Bool) (σ : Nat → Tm S) (z : Red m n) :
    Red (tr i k σ m) (tr i k σ n) := by
  induction z generalizing k σ with
  | refl => exact .refl
  | trans _ _ x y => exact (x k σ).trans (y k σ)
  | beta =>
    simp only [tr, walk, NormalReturn.marked, off]
    exact Red.beta.trans (h.plug _ _ _ _)
  | pi _ _ x y => exact .pi (x _ _) (y _ _)
  | lam _ _ x y => exact .lam (x _ _) (y _ _)
  | app z _ x y => exact h.map (fun e => markedRed e z) (x k σ) (y k σ)

theorem Law.inner (h : Law i S) (x : Red (b.sub (lift ε)) d) (y : Red (a.sub ε) c) :
    Red ((tr i one (single a) b).sub ε) (tr i one (single c) d) := by
  refine Red.trans ?_ (h.reduce one (single c) x)
  apply h.subst
  · rintro (_ | j) z
    · rfl
    · cases z
  · rintro (_ | j)
    · exact y
    · change Red (ε j) (tr i one (single c) (sh (ε j)))
      rw [beneath]; exact .refl

theorem law (i : Nat) : Law i S := by
  induction i with
  | zero => intro p q ε f g a c _ x y; exact .app x y
  | succ i j =>
    intro p q ε f g a c keep x y
    have t := (Red.app x y).trans (fireRed (i+1) q g c)
    cases p with
    | false => exact t
    | true =>
      cases f with
      | lam A b =>
        obtain ⟨_, _, rfl, _, u⟩ := Root.fromLam x
        rw [keep rfl, contract, contract]
        exact j.inner u y
      | _ => exact t

end FrontierResearch.SupplyReturn
