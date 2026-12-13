import FrontierResearch.PairWitness.Controls

/-!
Double the C018 construction component by component. All of this module
uses ★:★. Its one free variable takes T, B and a member of Πz:T.B z.
-/
namespace FrontierResearch.ExtraArgument.Literal
open Tm Regular
open PairWitness (up)
abbrev Term := Tm Nat
def s : Term := sort 0
def arr (A B : Term) := pi A (up B)
def pow (A : Term) := arr A s

-- Positive sort labels in the compact syntax are closed abbreviations.
-- Decode expands them before any PTS claim is made.

def a2 (f x y : Term) := app (app f x) y
def a4 (f x y z w : Term) := a2 (a2 f x y) z w
def a6 (f x y z w u v : Term) := a2 (a4 f x y z w) u v
def twice (t : Term) := up (up t)

-- Under X, X′
def L (X Y : Term) := pi X (pow (app (up Y) (var 0)))
def M (X Y p : Term) := pi X (pi (app (up Y) (var 0))
  (pow (a2 (twice p) (var 1) (var 0))))
def F (X Y : Term) := pi (L X Y) (pow (M (up X) (up Y) (var 0)))
def F' (X Y t : Term) := pi (L X Y) (pi (M (up X) (up Y) (var 0))
  (pow (a2 (twice t) (var 1) (var 0))))
def fTy := arr (F (var 1) (var 0)) (var 1)
def fTy' := pi (F (var 2) (var 1))
  (arr (F' (var 3) (var 2) (var 0)) (app (var 2) (app (var 1) (var 0))))
def allZ (b : Term) := pi s (pi (pow (var 0)) (pi fTy (pi fTy' b)))
def funZ (b : Term) := lam s (lam (pow (var 0)) (lam fTy (lam fTy' b)))
def atZ (x : Term) := a4 x (var 3) (var 2) (var 1) (var 0)
def U : Term := sort 1
def def1 : Term := allZ (F (var 3) (var 2))
def U' : Term := sort 2
def def2 : Term := lam U (allZ (F' (var 3) (var 2) (atZ (var 4))))
def funX (b : Term) := lam U (lam (app U' (var 0)) b)
def allX (b : Term) := pi U (pi (app U' (var 0)) b)
def funP (b : Term) := lam (L U U') (lam (M U U' (var 0)) b)
def allP (b : Term) := pi (L U U') (pi (M U U' (var 0)) b)

-- Under Z, p, b, x, x′
def foldX (x : Term) := a4 x (var 7) (var 6) (var 5) (var 4)
def pull (w : Term) := funX (a2 (twice w) (app (var 5) (foldX (var 1)))
  (a2 (var 4) (foldX (var 1)) (foldX (var 0))))
def algBody := funZ (lam (L (var 3) (var 2)) (lam (M (var 4) (var 3) (var 0))
  (a2 (var 6) (pull (var 1)) (pull (var 0)))))
def tau : Term := sort 3
def def3 : Term := lam (F U U') algBody
def tau' : Term := sort 4
def def4 : Term := lam (F U U') (lam (F' U U' (var 0)) algBody)
def proj (x : Term) := a4 x U U' tau tau'
def d (x : Term) := app tau (proj x)
def d' (x y : Term) := a2 tau' (proj x) (proj y)
def plus (w : Term) := funX (a2 (twice w) (d (var 1)) (d' (var 1) (var 0)))
def step (w : Term) := funP (a2 (twice w) (plus (var 1)) (plus (var 0)))

def uTy (x p b : Term) := a2 (proj x) p b
def vTy (y p b u : Term) := app (a2 (proj y) p b) u
def Jbody (p b tail : Term) := allX (pi (uTy (var 1) (twice p) (twice b))
  (pi (vTy (var 1) (up (twice p)) (up (twice b)) (var 0)) tail))
def J (p b : Term) := Jbody p b (a2 (twice (twice p)) (var 3) (var 2))
def J' (p b h : Term) := Jbody p b (app (a2 (twice (twice b)) (var 3) (var 2))
  (a4 (twice (twice h)) (var 3) (var 2) (var 1) (var 0)))
def omega : Term := sort 5
def def5 : Term := app tau (funP (J (var 1) (var 0)))
def omega' : Term := sort 6
def def6 : Term := a2 tau' (funP (J (var 1) (var 0)))
  (funP (lam (J (var 1) (var 0)) (J' (var 2) (var 1) (var 0))))

def diagBody (x y tail : Term) := allP (pi (uTy (twice x) (var 1) (var 0))
  (pi (vTy (up (twice y)) (var 2) (var 1) (var 0)) tail))
def moved (p x y : Term) := a2 p (d (twice (twice x))) (d' (twice (twice x)) (twice (twice y)))
def diag (x y : Term) := diagBody x y (moved (var 3) x y)
def diag' (x y c : Term) := diagBody x y (app (moved (var 2) x y)
  (a4 (twice (twice c)) (var 3) (var 2) (var 1) (var 0)))
def delta : Term := sort 7
def def7 : Term := funX (pi (diag (var 1) (var 0)) (pi (diag' (var 2) (var 1) (var 0)) s))
def delta' : Term := sort 8
def def8 : Term := funX (lam (a2 delta (var 1) (var 0)) (pi (diag (var 2) (var 1))
  (pi (diag' (var 3) (var 2) (var 0)) (pow (a2 (var 2) (var 1) (var 0))))))

def initC (w : Term) := funP (lam (J (var 1) (var 0)) (lam (J' (var 2) (var 1) (var 0))
  (a4 w omega omega' (plus (var 1)) (plus (var 0)))))
def initH (body : Term) := funX (lam (uTy (var 1) delta delta')
  (lam (vTy (var 1) delta delta' (var 0))
  (lam (diag (var 3) (var 2)) (lam (diag' (var 4) (var 3) (var 0)) body))))
def run (w u v c b : Term) := a6 w delta delta' u v (step c) (step b)
def inner (w : Term) := run w (var 3) (var 2) (var 1) (var 0)
def node (A B : Term) := pi A (app (up B) (var 0))
def handler := pi s (pi (pow (var 0)) (pow (node (var 1) (var 0))))

def C (j : Nat) : Nat → Term
  | 0 => initC (var j)
  | i+1 => step (C j i)
def H (j : Nat) : Nat → Term
  | 0 => initH (if j = 1 then node (inner (var 1)) (inner (var 0))
               else a2 (var 6) (inner (var 1)) (inner (var 0)))
  | i+1 => plus (H j i)
def stage (j i : Nat) := run (C j i) (H 1 i) (H 0 i) (C 1 i) (C 0 i)

def abbreviations : List Term := [def1, def2, def3, def4, def5, def6, def7, def8]

end FrontierResearch.ExtraArgument.Literal
