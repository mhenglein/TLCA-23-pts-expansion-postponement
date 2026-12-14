import FrontierResearch.LastCall

namespace FrontierResearch.LastCall
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
open NormalTelescope (Rules Tel Supply prod feed skip tail system)
open NormalReturn (one weaken beneath tr up marked call arr arrRen noPiRen shift start plug reduce markedRen markedRed fire devApp devInst smartDev notLambda)
open SortWitness (NoPi)
open Demand (Uses)
open LambdaInput (Cofinal)
open Delay (advance)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p q s t : S}
  {A B C L X Y T U V W I E f g b c a d m n z w : Tm S}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j o lo : Nat}
  {k l : Nat → Bool}

def Track (P : Spec S) (Γ : List (Tm S)) (f T : Tm S) :=
  NonLam f ∨ (Fits f T ∧ ∃ s, R P Γ T (sort s))

theorem Track.project (t : Track P Γ f T) (r : Red T U) : Track P Γ f U := by
  rcases t with n | ⟨w, y⟩
  · exact .inl n
  cases w.normal.frozen r
  exact .inr ⟨w, y⟩

structure ChainEnv (P : Spec S) (Γ Δ : List (Tm S)) (k : Nat → Bool)
    (σ : Nat → Tm S) : Prop where
  valid : Valid P .only Δ
  vars : ∀ {i A}, Lookup Γ i A → R P Δ (σ i) (tr k σ A)
  track : ∀ {i A}, Lookup Γ i A → k i = true → Track P Δ (σ i) (tr k σ A)

theorem shiftPlain (p : NonLam f) : NonLam (sh f) := by
  cases f with
  | lam => exact (p rfl).elim
  | _ => intro _ _ e; cases e

theorem ChainEnv.extend (v : ChainEnv P Γ Δ k σ) (d : R P Δ (tr k σ A) (sort s)) :
    ChainEnv P (A :: Γ) (tr k σ A :: Δ) (up k) (lift σ) where
  valid := v.valid.extend d
  vars h := by
    cases h with
    | zero => rw [← shift]; exact .start d
    | succ h => rw [← shift]; exact .wk (v.vars h) d
  track h e := by
    cases h with
    | zero => cases e
    | succ h =>
      rw [← shift]
      rcases v.track h e with p | ⟨x, _, y⟩
      · exact .inl (shiftPlain p)
      · exact .inr ⟨x.rename _, _, .wk y d⟩

theorem ChainEnv.tail (v : ChainEnv P (A :: Γ) Δ k σ) :
    ChainEnv P Γ Δ (fun i => k (i+1)) (fun i => σ (i+1)) where
  valid := v.valid
  vars h := by
    have x := v.vars (.succ h)
    rwa [weaken] at x
  track h e := by
    have x := v.track (.succ h) e
    rwa [weaken] at x

theorem atProduct (u : NoPi A) (w : NF B) (t : R P Γ (pi A B) (sort s))
    (x : R P Γ f (pi A B)) (y : R P Γ a A) : R P Γ (call true f a) (B.inst a) := by
  cases f with
  | lam L b =>
    obtain ⟨_, _, g, d, _⟩ := Repair.generation x
    obtain ⟨_, _, e, l, r⟩ := g.pi_inv
    cases e
    obtain ⟨_, p⟩ := domain t
    obtain ⟨_, k, j⟩ := NeutralSubst.move u p (.red l) d
    have h := w.down ((Conv.red k).symm.trans (.red r))
    exact instantiate (.reduce rfl j h) y
  | _ => exact .app x y

theorem follow (t : Track P Γ f (pi A B)) (x : R P Γ f (pi A B)) (y : R P Γ a A) :
    R P Γ (call true f a) (B.inst a) ∧ Track P Γ (call true f a) (B.inst a) := by
  rcases t with n | ⟨w, _, s⟩
  · rw [plain n]; exact ⟨.app x y, .inl (by intro _ _ e; cases e)⟩
  have g : ∀ {T}, Chain T → B = T.ren Nat.succ → Track P Γ (call true f a) (B.inst a) := by
    rintro T h rfl
    obtain ⟨_, b⟩ := codomain s
    have v := instantiate b y
    rw [inst_ren_succ] at v ⊢
    exact .inr ⟨.rest h, _, v⟩
  cases w with
  | first _ _ h =>
    obtain ⟨_, _, k, j, _⟩ := Repair.generation x
    obtain ⟨_, _, eq, _, p⟩ := k.pi_inv
    cases eq
    exact ⟨.reduce rfl (instantiate j y) (p.sub (single a)), g h rfl⟩
  | rest h =>
    cases h with
    | leaf _ p => exact (p .refl).elim
    | step _ p k => exact ⟨atProduct p (k.normal.ren _) s x y, g k rfl⟩
    | last _ p w q =>
      exact ⟨atProduct p w s x y, .inl (stop (Subject.sound x) (Subject.sound y) p q)⟩

theorem chainTyped (d : R P Γ m T) (v : ChainEnv P Γ Δ k σ) :
    R P Δ (tr k σ m) (tr k σ T) ∧
      (marked k m = true → Track P Δ (tr k σ m) (tr k σ T)) := by
  induction d generalizing Δ k σ with
  | ax h => exact ⟨v.valid.sorts h, by intro e; cases e⟩
  | start => exact ⟨v.vars .zero, v.track .zero⟩
  | @wk Γ m T _ _ _ _ i _ =>
    rw [weaken, weaken, ← markedRen m (ρ := Nat.succ) (k := fun n => k (n+1))
      (l := k) (fun _ => rfl)]
    exact i v.tail
  | prod _ _ r i j =>
    have x := (i v).1
    exact ⟨.prod x (j (v.extend x)).1 r, by intro e; cases e⟩
  | abs _ _ i j =>
    have y := (j v).1
    obtain ⟨_, h⟩ := domain y
    exact ⟨.abs (i (v.extend h)).1 y, by intro e; cases e⟩
  | @app Γ f a A B _ _ i j =>
    obtain ⟨x, h⟩ := i v
    have y := (j v).1
    have r := plug k σ B a
    rw [tr, marked]
    cases e : marked k f with
    | false => exact ⟨.reduce rfl (.app x y) r, by intro z; cases z⟩
    | true =>
      obtain ⟨u, t⟩ := follow (h e) x y
      exact ⟨.reduce rfl u r, fun _ => t.project r⟩
  | reduce _ _ r i =>
    obtain ⟨x, h⟩ := i v
    have q := reduce k σ r
    exact ⟨.reduce rfl x q, fun z => (h z).project q⟩
  | conv h => cases h

theorem chainSingle (x : R P Γ a A) (h : Fits a A) (g : R P Γ A (sort s)) :
    ChainEnv P (A :: Γ) Γ one (single a) where
  valid := valid x
  vars y := by
    cases y with
    | zero => rw [beneath]; exact x
    | succ u => rw [beneath]; exact (valid x).vars u
  track y e := by
    cases y with
    | zero => rw [beneath]; exact .inr ⟨h, _, g⟩
    | succ => cases e

end FrontierResearch.LastCall
