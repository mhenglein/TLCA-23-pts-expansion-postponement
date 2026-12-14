import FrontierResearch.MarkedStopRead
import FrontierResearch.DisjointProductPoint

namespace FrontierResearch.MarkedStop
open Tm Regular ContextStep BareResult Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {T U V X Y A B m a C Z : Tm S} {e q : S} {n k i : Nat} {σ : Nat → Tm S}

/-- A domain to which all ordinary assignments reduce if one
    assignment is exactly that domain. -/
def Rigid (P : Spec S) (C : Tm S) : Prop :=
  ∀ {Γ a X}, D P Γ a C → D P Γ a X → Red X C

private theorem change (d : D P Γ a X) (p : Red X C) : D P Γ a C := by
  rcases regular d with ⟨_,rfl⟩ | ⟨_,v⟩
  · cases p.fromSort; exact d
  exact .conv rfl d (Subject.reduction v p) (.red p)

theorem isolated (h : ∀ q, SortPaths.Joint P q e → q = e) : Rigid P (sort e) := by
  intro Γ a X d t
  have c := unique Reflection.oneSort.1 (Collapse.typing t) (Collapse.typing d)
  obtain ⟨_,l,r⟩ := c.join
  rw [Red.fromSort (s := ()) r] at l
  obtain ⟨U,k,f⟩ := Collapse.pull l (m := X) rfl
  cases U with
  | sort s =>
    cases h s (SortPaths.joint (change t k) d (.red .refl))
    exact k
  | _ => cases f

theorem fresh : Rigid Universal.Ω (Tm.sort none) :=
  isolated fun _ j => (DisjointProduct.same j).mpr rfl

theorem neutral (h : Bare C) (x : SortWitness.NoPi C) (y : SortWitness.NoSort C) :
    Rigid P C :=
  fun d t => h.down (SortWitness.uniqueAt x y d t).symm

private theorem applyVar (t : D P Γ a (pi A B)) (d : D P Γ A (sort q)) :
    D P (A :: Γ) (app (sh a) (var 0)) B := by
  have p := Has.app (B := underOne B) (Has.wk t d) (Has.start d)
  rwa [cancel] at p

theorem rigidPi (b : Bare A) (h : Rigid P B) : Rigid P (pi A B) := by
  intro Γ a X d t
  obtain ⟨_,_,r,p⟩ := SortPaths.commonDomain d t
  cases b.fixed p
  rcases regular d with ⟨_,bad⟩ | ⟨_,v⟩
  · cases bad
  obtain ⟨_,w⟩ := domain v
  exact r.trans (.pi .refl (h (applyVar d w) (applyVar (change t r) w)))

/-- Only the last result matters for possible ordinary ambiguity.
    Domains may be arbitrary lambda-free terms. -/
inductive End (P : Spec S) : Tm S → Prop
  | reforms {C : Tm S} : Reforms P → Bare C → End P C
  | rigid {C : Tm S} : Bare C → (∀ ρ, Rigid P (C.ren ρ)) → End P C

theorem End.fresh : End Universal.Ω (Tm.sort none) := .rigid .sort fun _ => MarkedStop.fresh

theorem End.variable (i : Nat) : End P (var i) :=
  .rigid .var fun _ => neutral .var (fun r => by cases Bare.var.fixed r)
    (fun r => by cases Bare.var.fixed r)

theorem End.app (h : Bare X) (g : Bare Y) : End P (app X Y) :=
  .rigid (.app h g) fun ρ => by
    have b := (Bare.app h g).rename ρ
    intro Γ a L d t
    exact neutral b (fun r => by cases b.fixed r) (fun r => by cases b.fixed r) d t

theorem End.pi (h : Bare A) (u : End P B) : End P (pi A B) := by
  cases u with
  | reforms f b => exact .reforms f (.prod h b)
  | rigid b r => exact .rigid (.prod h b) fun ρ => rigidPi (h.rename ρ) (r (under ρ))

def Ready (P : Spec S) (n : Nat) (C : Tm S) : Prop :=
  ∀ σ, Keeps n 0 σ → Bare (C.sub σ) ∧ (Reforms P ∨ Rigid P (C.sub σ))

theorem keepsVars (w : Keeps 0 0 σ) : ∃ ρ : Nat → Nat, σ = fun i => var (ρ i) := by
  have y (i : Nat) : ∃ j, σ i = var j := by
    obtain ⟨j,_,s⟩ := w i (Nat.zero_le i)
    exact ⟨j,s⟩
  exact ⟨fun i => Classical.choose (y i), funext fun i => Classical.choose_spec (y i)⟩

theorem End.ready (g : End P C) : Ready P 0 C := by
  intro σ w
  obtain ⟨ρ,rfl⟩ := keepsVars w
  rw [← ren_as_sub]
  cases g with
  | reforms c b => exact ⟨b.rename ρ,.inl c⟩
  | rigid b r => exact ⟨b.rename ρ,.inr (r ρ)⟩

theorem Ready.here (h : Ready P n C) : Bare C ∧ (Reforms P ∨ Rigid P C) := by
  simpa only [sub_id] using h var (fun i _ => ⟨i,Nat.zero_le _,rfl⟩)

theorem Ready.move (h : Ready P n C) (g : Keeps n k σ) : Ready P k (C.sub σ) := by
  intro τ w
  rw [sub_sub]
  apply h
  intro i u
  obtain ⟨j,l,v⟩ := g i u
  simp only [v,sub]
  exact w j l

theorem atStop (g : Ready P n C) (y : D P Γ a C) (h : Red Z (mark i))
    (d : R P Γ (Z.inst a) (sort q)) : R P Γ (app (var i) a) (sort q) := by
  rcases g.here with ⟨b,c|c⟩
  · exact restore c h d
  have w : D P Γ (app (var i) a) (sort q) :=
    Subject.reduction (Subject.sound d) (h.sub (single a))
  cases view w with
  | app x u t =>
    obtain ⟨_,r,l⟩ := Bare.var.infer (valid d) x
    obtain ⟨_,_,rfl,v,f⟩ := r.pi_inv
    have p := b.down ((Conv.red v).symm.trans (.red (c y u)))
    obtain ⟨_,a'⟩ := read h d
    have e := Has.reduce rfl a' (c y (Subject.sound a'))
    obtain ⟨_,z,j⟩ := ((Conv.red (f.sub (single a))).symm.trans t).join
    cases j.fromSort
    exact .reduce rfl (.app (.reduce rfl l (.pi p .refl)) e) z

end FrontierResearch.MarkedStop
