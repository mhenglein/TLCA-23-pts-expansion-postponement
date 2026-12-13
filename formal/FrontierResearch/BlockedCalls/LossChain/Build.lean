import FrontierResearch.BlockedCalls.LossChain.Probe

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

/- All three formation premises are unrestricted in ★:★. -/
section
open Loop (Term s)
open Delay (P)
variable {Δ : List Term} {W V Z J U C F G H : Term}

private theorem sorted (d : D Delay.P Δ W V) : D Delay.P Δ V s := by
  rcases regular d with ⟨_,rfl⟩ | ⟨_,t⟩
  · exact (valid d).sorts trivial
  exact t

private theorem bind (d : D Delay.P Δ W s) (u : D Delay.P (W :: Δ) V Z) :
    D Delay.P Δ (lam W V) (pi W Z) :=
  .abs u (.prod (u := ()) d (sorted u) trivial)

private theorem marker (x : D Delay.P Δ W s) (j : D Delay.P Δ J s)
    (z : D Delay.P (J :: Δ) (pi F G) s) :
    ∃ K, D Delay.P Δ (markType () K J (pi F G) (F.ren Nat.succ) W) s := by
  obtain ⟨_,f⟩ := domain z
  have a := Has.wk f z
  have h := Has.wk (Has.start z) a
  have t := Has.app h (Has.start a)
  have p := bind j (bind z (bind a t))
  have k := sorted p
  have i : D Delay.P (_ :: Δ) s s := (valid k).extend k |>.sorts trivial
  have g := bind k (bind i (Has.start i))
  exact ⟨_,Has.app (Has.app g p) x⟩

private theorem change (d : D Delay.P (W :: Δ) V Z) (j : D Delay.P Δ J s)
    (h : Red J W) : D Delay.P (J :: Δ) V Z := by
  have v : MapTo Delay.P .ordinary (W :: Δ) (J :: Δ) var := by
    refine ⟨(valid j).extend j,?_⟩
    intro i U l
    rw [sub_id]
    cases l with
    | zero => exact .conv rfl (.start j) (.wk (Subject.reduction j h) j) (.red (h.ren _))
    | succ g => exact .wk ((valid j).vars g) j
  simpa only [sub_id] using transport d v

private theorem absChange (v : D Delay.P Δ (pi W Z) s) (u : D Delay.P (W :: Δ) V Z)
    (j : D Delay.P Δ J s) (h : Red J W) (c : Conv (pi W Z) U) (tU : D Delay.P Δ U s) :
    D Delay.P Δ (lam J V) U := by
  have t := bind j (change u j h)
  -- Supply the old assigned type using its ordinary sorting.
  exact .conv rfl (.conv rfl t v (.red (.pi h .refl))) tU c

theorem construct (d : D Delay.P Δ W V) (h : Book W) :
    ∃ X, Coat W X ∧ D Delay.P Δ X V := by
  induction h generalizing Δ V with
  | var => exact ⟨_,.var,d⟩
  | sort => exact ⟨_,.sort,d⟩
  | app _ _ u v =>
    cases view d with
    | app f a e =>
      obtain ⟨_,k,p⟩ := u f
      obtain ⟨_,l,q⟩ := v a
      refine ⟨_,.app k l,.conv rfl (.app p q) (sorted d) (Conv.trans (.red ?_) e)⟩
      exact Root.arg _ l.erase
  | pi _ _ u v =>
    cases view d with
    | prod f a _ e =>
      obtain ⟨_,k,p⟩ := u f
      obtain ⟨_,l,q⟩ := v a
      exact ⟨_,.pi k l,.conv rfl (.prod p (change q p k.erase) trivial) (sorted d) e⟩
  | @lam L b _ _ _ _ u v _ w =>
    cases view d with
    | abs a g e =>
      obtain ⟨_,r⟩ := domain g
      obtain ⟨_,k,p⟩ := u r
      obtain ⟨_,l,q⟩ := v a
      by_cases b0 : Hit 0 b
      · obtain ⟨_,_,t,_,_,j⟩ := atBinder b0 a
        have prod := Subject.reduction r t.red
        obtain ⟨_,y⟩ := domain prod
        obtain ⟨_,z⟩ := codomain prod
        obtain ⟨_,c,cz⟩ := w b0 _ _ t _ _ j (Subject.reduction z j.red)
        cases c with
        | pi m n =>
          obtain ⟨_,g'⟩ := marker p y cz
          have ne : b ≠ var 0 := by rintro rfl; cases b0
          exact ⟨_,.tag k l ne t j (.pi m n),
            absChange g q g' (eraseMark.red.trans k.erase) e (sorted d)⟩
      · exact ⟨_,.plain k l (fun σ x => b0 (x.reflect (fresh σ) a rfl)),
          absChange g q p k.erase e (sorted d)⟩
end

end FrontierResearch.BlockedCalls.LossChain
