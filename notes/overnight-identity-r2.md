# Which returns could defeat the closed identity?

15 December 2026 · Codex identity R2 · [#137 claim](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7721732482) · [#139 controls](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/139) · base `db49c797f14fe2dbbcd26aad2771f14a32b463f7`

**Draft result.** Historical EP fails even at a
[closed β-normal target](#123-one-contraction-to-a-closed-normal-counterexample).
The [hidden product](#124-two-redexes-in-the-hidden-product)
has two redexes. Either step destroys every R
typing. The [answer to §7](#121-the-hidden-product-and-one-written-use)
turns on the use of an argument as a declaration.
[One bare operand](#131-one-bare-operand-in-a-fully-normal-subject)
suffices even in a normal open subject. The
[minimum is two lookups](#132-how-many-lookups-are-needed)
including the hidden product proof.
The [first non-bare use can be arbitrarily deep](#133-a-hidden-use-at-any-prescribed-depth)
with the very same one-step change.

At the fixed identity, [three single steps](#125-the-exact-loop-in-three-single-steps)
suffice with one written use. [The upper test](#127-the-three-steps-and-the-two-endings)
uses [an exact substitution lemma](#126-keeping-the-exact-type-at-a-fresh-input).
The minimum is [three even for repeated uses](#129-repeated-uses-and-a-necessary-mismatch-in-a-product-proof).
[One extra check](#130-the-missing-four-step-case) raises it to four,
and [Q](#128-why-two-steps-cannot-suffice) to five.
Even at three steps the [minimum proof rank is unbounded](#134-three-steps-at-the-identity-with-unbounded-proof-rank).
[Regenerate the six local Lean tests](#122-regenerating-the-checked-inputs).

[Counterexample](#113-a-candidate-counterexample-in-the-one-sort-system) · [Finite declarations](#114-the-two-finite-declarations) · [All reductions](#115-every-assignment-of-every-later-reduct) · [Identity](#116-the-closed-normal-input-at-the-exact-identity) · [Shorter proof](#117-one-finite-obstruction-and-a-local-lean-test) · [Exact edge](#119-a-local-lean-check-of-the-exact-edge) · [One step](#120-the-last-contraction-in-a-declaration)

## 113. A candidate counterexample in the one-sort system

**16 December 2026. Draft for adversarial review, outside main.**
The following is an end-to-end ordinary argument for a **negative**
answer to historical EP. It includes a closed normal function at
the fixed identity in #137. Verification is partial. No claim
of priority or change to the published status is intended.

Use [the original judgments](../research/problem.md), with
**e:e and (e,e,e)**. The one-sort table suffices. In fact any
table containing these two entries will do. Write D for ordinary
typing and R for typing with reduction on assignments alone.
The abstraction rule in both requires the product **as a
subject** at some sort. Reductions ↠ are compatible β reductions,
including zero steps, under binders and in annotations. Use
fresh names throughout. Arrows abbreviate nondependent products.

### The mechanism

Given T,b form

    F(T,b) = Πk:((e→T)→e). k (λt:e.b) .

Construct pairs (Tₙ,bₙ) in one fixed two-variable context Γ.
Put Fₙ = F(Tₙ,bₙ). The target equations are

    Γ ⊢D T₀:e                  Γ ⊢D b₀:F₁
    Tₙ ↠ Fₙ₊₁                                                   (118)
    bₙ ↠ b′,    Γ,Ξ ⊢R b′:W     imply     Fₙ₊₁ ↠ W              (119)

for every n and every suffix Ξ, weakening the displayed
syntax. In fact (119) tolerates reducing the declarations
of Γ. These two equations go in **different places** in
a derivation. In D, convert b₀ to T₀ before introducing t.
In R, (119) makes a product unavoidable as the assignment.
Its sorting needs the next introduction. The assignment
cannot be changed back to the unexposed T₀.

This is the change from §105. There the unexposed application
was an R answer. Here a **pair** carries both a program returning
a type and a variable returning a term. The variable is declared
at the already exposed answer, on *generic* inputs. The next
pair supplies these inputs without either variable mentioning
itself in its own declaration. The indices adapt the
[Barthe–Coquand construction](../sources/README.md#a-looping-family-as-a-test-for-induction)
used in [C018](../research/claims/C018.md). Compare the
[first returns in §82](#82-an-infinite-run-with-the-first-assignments)
and their forced shortening in §110. Here the two programs
supply dependent arguments. No return has to convert to e.

### Why this would suffice

The two declarations of Γ will be closed and R-sorted at e.
From (118), conversion to the sorted T₀ gives b₀:T₀ in D.
Weaken under k and t and use the product e→T₀ at sort e.
Thus Γ ⊢D F₀:e. The same calculation closes with products
over Γ to give a closed ordinary judgment at e.

Suppose any reduct of Fₙ has **any** R typing, for some n.
We can even relax lookup to use the declaration directly
and use axioms in any context, dropping the explicit
weakening rule. Keep the other R rules. Every R proof maps
to this system by induction. Weakening is admissible there
by renaming along an inclusion preserving lookup, lifting
the inclusion under binders. Hence it suffices to exclude
finite proofs in this relaxed system. We prove (119) for
that system as well.

Among all n, allowed contexts and reducts choose a shortest
such proof. The reduct still has the outer product and
codomain k (λt:e.b′) for bₙ ↠ b′. Strip final assignment
reductions at each inversion. Product formation, application
and abstraction force a premise typing b′:W and a proof
sorting Πt:e.W. Product inversion on **that proof** gives
a strictly smaller proof sorting W under the fresh binders.
By (119), W is a reduct of Fₙ₊₁. This contradicts minimality.
No R subject reduction, context conversion or choice of
a preferred sort in an R proof was used.

Closing the two declarations also preserves the exclusion.
Any reduct of the closing products has reduced declarations
and a reduct of the same body. Invert both products.
The target e has no proper reduct. Thus both the direct
historical ending and the optional last expansion require
the impossible R judgment at e. For the optional step even
its other premise, the R sorting of e, is available.
[The printed display](../research/claims/C001.md) reverses
the arrow. Its separate refutation is not used here.

## 114. The two finite declarations

All expressions below are finite abbreviations in the
one-sort calculus. A list following Π or λ is a sequence
of individual binders. When we define a term on a displayed
telescope we mean its lambda abstraction. We distinguish
this from meta-level notation such as F(T,b), which just
inserts syntax. Repeated occurrences may be copied.

### Two levels of arguments

For X:e and Y:X→e use the telescopes and types

    P(X,Y)       = Πx:X. Y x → e
    Q(X,Y,p)     = Πx:X. Πz:Y x. p x z → e
    pairs(X,Y)   = (p:P(X,Y), q:Q(X,Y,p))
    D₀(X,Y)      = Π pairs(X,Y). e
    D₁(X,Y,a)    = Π pairs(X,Y). a p q → e       (a:D₀(X,Y)) .

Let A be the four declarations

    X:e,  Y:X→e,  f:D₀(X,Y)→X,
    g:Πa:D₀(X,Y). D₁(X,Y,a) → Y (f a) .

Write w A for the four applications w X Y f g. Put

    U = Π A. D₀(X,Y)
    V = λw:U. Π A. D₁(X,Y,w A) .

For a term p over A use the syntactic abbreviation

    move(p) = λw:U.λs:V w. p (f (w A)) (g (w A) (s A)) .

Use this same expression with q in place of p.
Define

    τ = λa:D₀(U,V). λ A. λ pairs(X,Y). a move(p) move(q)
    υ = λa:D₀(U,V). λb:D₁(U,V,a).
                      λ A. λ pairs(X,Y). b move(p) move(q) .

For x:U, z:V x write

    σ(x) = x U V τ υ             σ(z) = z U V τ υ
    dx   = τ (σ(x))              d′xz = υ (σ(x)) (σ(z))
    m⁺   = λx:U.λz:V x. m (dx) (d′xz)
    S m  = λ pairs(U,V). m (p⁺) (q⁺) .

Here dx and d′xz denote syntax built from the indicated
x,z. These are not applications of the later context
variable d. The uses of plus on p,q and S on arbitrary
m all use fresh binders.

For p,q in pairs(U,V) set

    Jargs(p,q) = (x:U, z:V x, y:σ(x) p q, r:σ(z) p q y,
                  c:p x z, w:q x z c)
    J(p,q)     = Π Jargs(p,q). e
    J₁(p,q,h)  = Π Jargs(p,q). h x z y r c w     (h:J(p,q)) .

Let

    j  = λ pairs(U,V). J(p,q)
    j₁ = λ pairs(U,V). λh:J(p,q). J₁(p,q,h)
    Ω  = τ j                      Ω₁ = υ j j₁ .

For x:U, z:V x take another telescope

    Eargs(x,z) = (pairs(U,V), y:σ(x) p q, r:σ(z) p q y,
                  c:p (dx) (d′xz), w:q (dx) (d′xz) c)
    E(x,z)     = Π Eargs(x,z). e
    E₁(x,z,b)  = Π Eargs(x,z). b p q y r c w       (b:E(x,z))
    Δ           = λx:U.λz:V x. E(x,z)
    Δ₁          = λx:U.λz:V x.λb:Δ x z. E₁(x,z,b) .

### The two programs and the two variables

For the first row use the telescope

    L = (pairs(U,V), h:J(p,q), l:J₁(p,q,h),
         v:p Ω Ω₁, w:q Ω Ω₁ v) .

For the second use Jargs(Δ,Δ₁). Define the two bodies
over these respective telescopes by

    B = F(h Ω Ω₁ (h⁺) (l⁺) v w, l Ω Ω₁ (h⁺) (l⁺) v w)
    N = F(c Δ Δ₁ y r (S c) (S w), w Δ Δ₁ y r (S c) (S w)) .

Use exactly the **same bodies** for λ and Π.

    C = λ L. B                        Cᵀ = Π L. B
    H = λ Jargs(Δ,Δ₁). N              Hᵀ = Π Jargs(Δ,Δ₁). N
    Γ = d:Cᵀ, l:Hᵀ .

In the last line l is a new free variable, distinct
from all bound names in B and elsewhere. C,H are
closed lambda terms. Cᵀ,Hᵀ are the closed types of
the two variables. They are **not** the types
assigned to C,H. We need no inhabitants of these
types in the empty context.

### Checking the ordinary derivation

Here are the domain matches in detail. All products
used for declarations have sort e. For the elementary
telescopes this follows by formation, since each last
family application returns e. With A in scope,
w A:D₀(X,Y) and s A:D₁(X,Y,w A) for w:U,s:V w.
Thus the two arguments of p in move have types
X and Y at the first argument. The moved p has
type P(U,V), and the moved q has type Q at that
moved p by β conversion. Consequently

    U:e     V:U→e     τ:D₀(U,V)→U
    υ:Πa:D₀(U,V). D₁(U,V,a) → V (τ a) .

For υ, the result on X,Y,f,g,p,q is a function
of type a move(p) move(q) → e. Reducing τ in
V (τ a) gives that very domain for the function.
These four terms therefore fill A. In particular
σ(x):D₀(U,V), σ(z):D₁(U,V,σ(x)), dx:U and
d′xz:V (dx). Plus takes p,q to another legal pair.
The J and E telescopes now form directly. In
particular j,j₁ have the two D types at U,V,
so Ω:U, Ω₁:V Ω. Also Δ,Δ₁ fill pairs(U,V).

Substituting U,V,τ,υ for X,Y,f,g in move(p)
gives exactly p⁺. Hence, for either row,

    σ(dx)   p q ↠ σ(x) (p⁺) (q⁺)
    σ(d′xz) p q ↠ σ(z) (p⁺) (q⁺)
    σ(Ω)    p q ↠ J(p⁺,q⁺)
    σ(Ω₁)   p q h ↠ J₁(p⁺,q⁺,h) .                         (120)

The last two equations follow by unfolding j,j₁.
Here nonvariable arguments of σ mean the same
four applications as above.

* In L, shift x,z in the types of h,l. By the
  first two equations, h⁺:J(p⁺,q⁺) and
  l⁺:J₁(p⁺,q⁺,h⁺). The last two equations
  allow exactly these arguments after Ω,Ω₁.
  The final two arguments are v,w by L. Thus
  the first field supplied to F in B has type e
  and the second has that first field as type.
* In Jargs(Δ,Δ₁), c:E(x,z) and w:E₁(x,z,c)
  by conversion. Applying to p⁺,q⁺ and using
  (120) gives S c:E(dx,d′xz) and
  S w:E₁(dx,d′xz,S c). For the last two
  arguments in these shifted telescopes use
  p⁺ (dx) (d′xz) and q⁺ (dx) (d′xz), which
  unfold to the required next shifts. These
  are just the last two inputs of c Δ Δ₁ y r
  and w Δ Δ₁ y r. So N has the same two field
  typings as B.

This proves B:e and N:e by the elementary
formation of F. It gives C:Π L.e, H:J(Δ,Δ₁)
and ordinary validity of Γ.

In Γ use the six arguments

    a = (Δ, Δ₁, H, l, S C, S d) .

They fill L. Indeed Hᵀ converts to J₁(Δ,Δ₁,H)
by contracting H under the last six products.
For S C and S d, (120) at Ω,Ω₁ gives

    S C : E(Ω,Ω₁)             S d : E₁(Ω,Ω₁,S C) .

Here after supplying p,q the two arguments for
C and d are at J(p⁺,q⁺), J₁(p⁺,q⁺,h), and
the two remaining types use p⁺ Ω Ω₁, q⁺ Ω Ω₁.
The terminal return of d at these arguments
is precisely the β instance of C there. This
checks the last conversion. All conversions
above are at sorted telescope types, or can be
made by joining the two domains at application.
We obtain T₀=C a:e and b₀=d a:B[a/L], the
two ordinary premises of §113. Section 116
also checks the initial assignments in R.

## 115. Every assignment of every later reduct

Start at c₀=C, d₀=d, h₀=H and l₀=l. Set

    cᵢ₊₁ = S cᵢ       dᵢ₊₁ = S dᵢ
    hᵢ₊₁ = hᵢ⁺        lᵢ₊₁ = lᵢ⁺ .

For i ≥ 0 use the lists

    Aᵢ = (Δ, Δ₁, hᵢ, lᵢ, cᵢ₊₁, dᵢ₊₁)
    Bᵢ = (Ω, Ω₁, hᵢ₊₁, lᵢ₊₁, cᵢ₊₁, dᵢ₊₁)

and define

    (T₂ᵢ,   b₂ᵢ)   = (cᵢ Aᵢ, dᵢ Aᵢ)
    (T₂ᵢ₊₁, b₂ᵢ₊₁) = (hᵢ Bᵢ, lᵢ Bᵢ) .

Juxtaposition with a list means successive application.
These formulas define finite syntax by induction on
i. They claim no equality between indices.

### The two head computations

In T₂ᵢ the i shifts feed the ith plus of
Δ and Δ₁ to C, leaving the last four arguments
unchanged. Contract the six lambdas of C. Its
body B ignores the first two variables and gives
exactly F₂ᵢ₊₁. In T₂ᵢ₊₁ the i shifts feed the
shifted Ω,Ω₁ pair to H. The last four arguments
are again intact. N ignores its first two
variables and gives F₂ᵢ₊₂. Both computations
take 2i+6 head steps. This proves (118), including
B[a/L]=F₁.

On b₂ᵢ and b₂ᵢ₊₁ the first 2i steps are
the very same shifts, ending with the variable
d or l applied to **six** arguments. Projecting
the six products of its declaration on those
arguments gives literally the same Fₙ₊₁ as
above. We still have to exclude different
answers before the shifts have been performed
and after arbitrary internal reductions.

### A path ending in an older variable

Fix a variable v of the context. Consider the
grammar

    m ::= v | m u | λx:A.m

where u,A are unrestricted and x is always
fresh for v. In particular the path into the
function of each application and the body of
each abstraction ends at that free v. Run m
on a list of arguments. Push an operand at
an application. At a lambda take the next
operand and substitute it in the body, stopping
if none is available. At v return the current
list. The path shortens at each step since
the substituted variable was not its endpoint.
Both b forms above run on the empty list and
return the six arguments just described.

**Reduction fact.** If the run ends at v
then reducing m and the initial arguments
in any way still gives a run ending at v.
Its returned list is a componentwise reduct
of the old list. To check one step, a change
in the argument list only changes operands
substituted in off-path positions. More
explicitly induct on path length allowing
reductions in the initial list and one step
in m. At an application either push and
use induction or, for a root contraction,
observe that the push and the following
pop already perform that contraction. At
a lambda a step in its annotation disappears.
A step in its body lifts after substituting
the same argument, and a reduction of the
argument lifts in all copies. Apply induction
with the fixed argument first and then with
the reduced copies, or separate the initial
list case as follows. For a list change alone
run on distinct fresh placeholders for the
arguments. The endpoint and the order of
the pushes and pops are fixed by the path.
Both output lists are instances of this
same list. Thus it suffices in the lambda
case with a step in the body to keep the
first operand fixed. The grammar is preserved
by all these steps. Iterate.

**Assignment fact.** Write X for the lookup
of v. If m has an R assignment W and the run
from the empty list returns u, then X can
give W by successively exposing products,
substituting the arguments of u and allowing
assignment reductions, including at the end.
This also holds for the relaxed rules of §113.

Here is a proof which does not assume R
substitution at the possibly changed domains.
Generalize to an arbitrary simultaneous **raw**
substitution ρ fixing v and acting freely on
all other variables, with arbitrary additional
binders renamed away from v. Run mρ on a list
a, ending at v with list u. Suppose Wρ gives
Z by the assignment calculation on a. Then
Xρ gives Z on u. Induct on the proof of m:W
in the relaxed rules.

* At v this is the hypothesis. For assignment
  reduction prefix its ρ instance.
* At application the function has product
  assignment Πx:A.D and the current return
  is D with the written operand substituted.
  Prepend its ρ image to a. The product gives
  that instantiated return in one projection.
  Apply induction on the function proof.
* At abstraction the list must be nonempty.
  The assigned product may have been reduced
  before the first projection. Its two fields
  can only reduce. Thus after substituting
  the first operand into the original
  specialized codomain, a reduction gives
  exactly the projected result. Apply induction
  on the body proof with ρ extended by this
  operand and the rest of a. Lookup of the
  older variable gives the same Xρ.
* Neither a sort nor a product has the indicated
  path. There are no other cases.

Use the identity substitution and no pending
arguments to conclude the assignment fact.

### Applying the facts

For any reduct of bₙ, the first fact gives
six inputs below the computed ones. The
second starts from the lookup of d or l,
which itself may have reduced from Cᵀ or
Hᵀ. These start with six literal products.
Any projections with reductions have output
below direct substitution of the original
six inputs. Indeed reductions of a product
stay in its fields, and substitution is
compatible with reducing both body and
argument. Apply this six times. The output
therefore reduces from Fₙ₊₁. This proves
(119) and completes the infinite descent of
§113. The proof does not rely on head
reduction preserving R or on any bounds in
the computational test.

## 116. The closed normal input at the exact identity

This section adds a finite computational certificate
to §§113–115. The historical counterexample above
does not depend on the following normalization of
individual pieces.

Write a hat for the β-normal form of an indicated
finite piece. No normal form of T₀ or F₀ is used.
Use fresh letters I and ι for the type and identity
called H and i in §1. Put

    I = ΠX:e.X→X                 ι = λX:e.λv:X.v
    G = I→e                      R₀ = Π L. e
    W = λf:R₀. Πd:Cᵀ.Πl:Hᵀ. f Δ Δ₁ H l (S C) (S d)
    g = λp:I. p (R̂₀→e) Ŵ Ĉ .

This has one occurrence of p, with three closed
normal arguments. Over the empty context the
[finite checker](../experiments/overnight-identity-r2/paired.py)
constructs R assignments g:G and ι:I and the
sorting g ι:e. It also checks g:G by the normal
assignment rules of §105, with **all subjects
in that proof normal**. These are positive
computations on finite trees with common subtrees
represented once. In particular reduction at a
variable application may normalize the substituted
*type*. We do not need the NF substitution lemma.

### The ten steps

The first four contractions are

    g ι → ι (R̂₀→e) Ŵ Ĉ → (λz:(R̂₀→e).z) Ŵ Ĉ
        → Ŵ Ĉ → Πd:Ĉᵀ.Πl:Ĥᵀ. Ĉ â .

Here â is the list a of §114 normalized **argument
by argument**. Indeed in W the final head f is a
variable, so its normalization leaves all six
applications. Hats on Cᵀ and Hᵀ apply to the
whole declaration types. Take six head steps
under the two products. The result has body
B with the six normal inputs substituted in
the normalized open body. This is a reduct
of F₁=B[a/L] by compatibility of substitution
with reducing both body and arguments. Thus
the ten-step endpoint and **every further
reduct** lack every R typing by §§113–115.
Ordinary subject reduction gives this endpoint
sort e. In particular the failure of handling
is at exactly (∅,g ι,e), with no restriction
on the reductions tried for recovery.

### Why the normal assignment certificate is enough

Use lower and upper in the sense of
[C033](../research/claims/C033.md#2-two-classes-of-arguments).
A legal triple is upper when it handles the
result after every permitted renaming and finite
list of lower inputs. Exchange lower and upper
for the lower test. Handling allows any further
reduct and any reduction of the requested type.
It is invariant under conversion of subject
or type by confluence. In particular membership
for a legal triple transports to a convertible
type when the new triple is legal. A lower
function on an upper input stays lower at a
sorted return, by concatenating the argument
lists. Variables in R-valid contexts are lower.
For that last fact, given reductions of the
neutral spine use handling on its arguments,
then join the successive domains starting at
lookup. The head remains the variable. These
facts are also used in §1.

**Sufficient certificate.** In a one-sort NF
proof with normal subjects throughout, send
the free variables to lower images by an
ordinary typed substitution into an R-valid
context of the ambient table. The image is
upper at the substituted assignment, and
lower for a variable spine. All the one-sort
types here are ordinarily sorted at e,
including e itself. We allow other products,
sorts and axioms in the ambient tests.

Induct on the certificate with all substitutions
allowed. A permitted renaming composes with
these data. Lookups, weakening and e give
the base cases. An application has a neutral
operator by normality and typing. Its image
is lower by induction, and its argument is
upper. Use the lower application fact. The
normalization in the NF result changes the
assignment only by conversion, which survives
substitution. For a product, handle any
reduction of its domain by induction, choosing
a further domain of R sort e. Extend the map
with the fresh lower variable at that domain,
using ordinary conversion at the original
one. Handle the codomain reduction there
and form the product. The result sort e
admits no inputs.

For an abstraction with an argument, ordinary
product injectivity lets the lower argument
serve as image of the fresh variable. Use the
body induction on it and the remaining list.
Confluence transfers handling back through
the head contraction. With zero inputs take
any reduction of the lambda. Recover a further
domain as in the product case. Under the fresh
variable obtain a further body typed in R at
some reduct of the substituted codomain.
Request **that very reduction** from the
induction hypothesis on the codomain formation
in the product premise. Reduce the body
assignment to its R-sorted response and
introduce. This gives a typing below the
substituted NF result because the original
binder annotation was normal. This proves
the certificate criterion without any
assumption on NF subject reduction.

Apply the criterion to g. The first test in
[the identity draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/3b4c94e5e1af2a0fe902f4e08a1de3230091144b/notes/2026-12-15-identity-self-loop.md#first-test-a-criterion-for-the-edge)
now gives the edge at (∅,ι,I), both in ★
and in Ω⁺. For clarity, take the lower class
and adjoin just the upper triple (∅,g,G).
The identity is still accepted against this
class. Its first argument must be at a type
convertible to e, so cannot be that extra
triple. The one-argument prefix contracts to
an identity at the supplied domain, which can
be repaired by handling that domain. A second
input is returned. A lower one accepts the
remaining upper list. If it is the extra g,
the context is empty and only one further
argument is possible. Its type converts to I,
so it cannot be g, since I and G are distinct
normal products. Thus it is lower and g
accepts it. The identity itself is therefore
upper. After adjoining it as an input too,
the list G,g,ι fails at e since ι G g ι reduces
to g ι. Here G:e is lower by its closed normal
R formation. This is the exact self-loop
claimed, subject to the certificate checks
and review of the negative argument above.

### Reproduction and scope

From the checkout root use

```sh
python3.12 -B experiments/overnight-identity-r2/paired.py
```

The program has no package dependencies. It
builds the two telescopes, infers by R without
an expansion rule, and checks the normal proof
separately. It checks (118) for five transitions
of lengths 6,6,8,8,10 and the matching literal
assignments, then the fixed path of 4+6 steps.
The closed g has 1,931,825 unshared nodes.
The code uses 28,720 shared nodes in the run,
including intermediate computations. Syntax
hashes are for comparisons only. Equality
checks use exact constructors and indices.
The quantified exclusion is the ordinary
proof in §§113–115. It is not inferred from
any of these finite results.

The [TLCA attribution](https://tlca.di.unito.it/opltlca/opltlcasu30.html)
to injective systems deserves particular care
because ★ is injective. [Barthe, Definition 22
and Proposition 24](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7F96FF1C8E04E3C4932AA574FFBD219A/S0956796899003573a.pdf/div-class-title-type-checking-injective-pure-type-systems-div.pdf#page=15)
use the classification-based Figure 3 abstraction
rule. The smaller proof at the heart of §113
is required by the traditional product premise.
It cannot be extracted from that classification
condition. [Poll's normalizing-type restriction](https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf#page=5)
also matters. A normal form of T₀ would contain
a strictly smaller normal form of T₁ by (118)
and the domain of k in F₁, and so on. T₀:e can
be used as a declaration. Neither the argument
nor the search for related work on 16 December
2026 is a claim of priority.

---

## 117. One finite obstruction and a local Lean test

**Question.** Does the literal closed product

    M = Πd:Cᵀ.Πl:Hᵀ.F₁

have ordinary type e while every R assignment
of every reduct fails? A targeted **local** Lean
4.33.1 test on 16 December answered yes. It
also checked the implication to **¬ EP** for the
one-sort table. This section gives the alternative
proof used in the test. The historical conclusion
requires neither the full sequence (118) nor the
normal assignment criterion of §116.

### A test on just three positions

Use the path and projection facts in
[§115](#115-every-assignment-of-every-later-reduct).
Fix any pure type specification. For a variable v
allow the following terms, with entirely arbitrary
annotations A,B and operands a,b.

    P(v) ::= v | λx:A.λy:B. P(v) a b

The x and y are fresh for v. A term of this form
accepts two inputs on its path to v, returns two
possibly changed inputs and preserves the entire
tail of the list. The wrapper pops twice, pushes
twice and proceeds to the shorter path. Moreover
substituting a term in P(w) for v puts the result
in P(w), even under simultaneous arbitrary
substitutions on the other variables. Both facts
follow by induction on the number of wrappers,
renaming under binders.

Call a term a frame over a set V of variables if
it has the shape

    Πk:A. k (λt:s. f a₁ a₂ a₃ a₄ a₅ a₆)

where s is a sort and each of **f, a₄, a₆** is in
P(v) for some v in V. The choices may differ.
The variables in V are older than k,t. There
are no further conditions. Call a declaration
type suitable if it has six leading products
and the remaining expression is a frame over
the fourth and sixth bound variables. Mark
each variable whose lookup is a reduct of a
suitable type, with the usual weakening. Old
marks survive further declarations by renaming.

**Exclusion.** In any context, no reduct of a
frame over marked variables has any R type.
Indeed, use the relaxed rules and the minimal
proof argument of §113. Invert a hypothetical
proof under the two new binders, allowing any
reduction of A. The run in the body reaches
a marked head with six operands. The last four
are unchanged, so positions four and six are
still of the required form. By §115, even
an assignment to a reduct of the body is
obtainable by projection from the head's lookup
on the **original returned list**. Projecting
from a reduct of the suitable type gives a
reduct of direct substitution into its final
frame. By the substitution fact for P this
is again a frame over marked variables, before
the reductions. Sorting the assignment in the
abstraction premise therefore gives a strictly
smaller forbidden proof. No closure of P under
arbitrary reduction is needed. A term such as
a partially contracted wrapper need not itself
belong to P.

In particular both Cᵀ and Hᵀ pass the syntactic
test. Their last frames use the fourth head l
or the sixth head w and keep the fourth and
sixth inputs in the required positions. The
same is true of F₀ and F₁ over d,l. Invert the
two closing products, whose domains may also
have reduced, to get the promised exclusion
for M. It works independently of the choice
of e, the product domains and even the sort
table. **Producing ordinary typing** is where
the actual domains in §114 are essential.

### Matching the positive and negative terms

Replace F₁ in M by T₀ and call the result M₀.
The test constructed the R proof of M₀:e from
[paired.py](../experiments/overnight-identity-r2/paired.py)
and checked M₀ ↠ M under both products.
Apply [soundness and ordinary subject reduction](../formal/FrontierResearch/Subject.lean#L127).
This proves D at M:e. It avoids needing ordinary
conversion by hand at F₀. Invert the disjunction
in [Final](../formal/FrontierResearch/Rules.lean).
Either choice supplies an R typing of M itself.
Take the reflexive instance of the exclusion.
The conclusion concerns the historical rule.
It does not use the collapse of Printed.

The Lean test used `Spec Unit` with both relations
constantly true, definitionally the table in
[Delay](../formal/FrontierResearch/Delay.lean#L22).
Its checks comprised the following.

* `Paired115.rawOne` universally excludes
  `R P Γ x X` given `Red M x`, for any Unit
  table P, Γ, x and X. It instantiates the
  sort-polymorphic argument above. The test
  proved the path fact by induction on a
  relaxed derivation under raw substitutions,
  the reduction fact by compatible parallel
  contraction, and the exclusion by induction
  on relaxed typing. It records, among other
  things, that the codomain of a typed product
  cannot be a reduct of a marked frame.
* `ok117` proves `D sys [] M (sort ())`.
  A generator supplied 13,979 instructions
  for shared syntax and proof terms. The
  proof builds R under a valid-context
  assumption. For applications it reduces
  the function type to a product and joins the
  two domains, reducing the product's domain
  and the argument type separately. It
  explicitly proves each abstraction's product
  sorting. Lookup, weakening and β substitution
  use the repository definitions. Lean checked
  the concrete substitutions by definitional
  equality. No decision oracle was assumed.
* `noEP117 : ¬ EP sys` combines them in the same
  input with **the same concrete M**. The two
  components and conclusion each report only
  `propext` and `Quot.sound` under `#print axioms`.
  The generator used ordinary kernel-checked
  theorem declarations. There was no native
  decision step, admitted statement or
  extra axiom.

The check used one thread, `lean -j1 --stdin`,
with Lean, FrontierResearch.Spines and
FrontierResearch.Pair. The 21 repository
sources in the import closure matched those in
the existing cache checkout at
`d5ffc42d26658f9278216e1efcda4b8c745dfef3`.
SHA-256 of the combined temporary input was
`1b0f95add4a08d514dcc5dada406ec055fcb1ca1a8311ac8cdaa6bfa8aeaaccb`.
A separate test also checked the exclusion
for closed F₀ and the ten-step endpoint.
Its input hash was
`bea46bcb9a61cd86ee425ac97bf7fd444c74a02709c4dbf082ed06a05282454d`.

**Limits.** These were targeted stdin tests.
See [§122](#122-regenerating-the-checked-inputs)
for the generator of the combined test. The
preliminary probes are recorded for provenance.
No new Lean file, release, fresh library build
or independent kernel replay is part of this
draft. This first conclusion does not use or
certify the upper-class argument at the fixed
identity. Sections 118–119 test that separately.

## 118. The ten-step test at the identity

**Question.** Can the very same normal g both
meet the positive test of §116 and fail to
handle e on ι? A second local stdin check used
the closed g from [paired.py](../experiments/overnight-identity-r2/paired.py).
It proved an inductive certificate Q, the R
typings g:G and g ι:e, ordinary typing at
the endpoint and the negation of
[Handles](../formal/FrontierResearch/Root.lean#L145)
for g ι at e. The §117 failure is already
enough for the historical conjecture. This
step concerns the **location** of the failure
in the argument graph.

Here is the complete certificate language in
the one-sort system. Contexts are written
oldest first. Use ordinary weakening of the
lookup in the variable clause.

1. At any context allow e:e and lookup.
2. For a product require its two Q formations
   at e in the respective contexts.
3. For a lambda require Q for its exact
   product at e, and Q for the body at the
   very codomain of that product.
4. For f a require f syntactically a variable
   or an application. Use Q on f:Πx:A.B and
   on a:A. The conclusion may have **any
   reduct** of B[a/x] as assignment.

All Q subjects are normal. Induct on the
proof, observing also that a variable or
application subject can never expose a lambda.
All Q judgments in R-valid contexts give the
indicated R judgments. In the lambda case
invert the product to get the valid extension.
The Q rules do not assume normal assignments.
In particular the reduction in clause 4 is a
proved path on an **assignment**. It creates
no head redex in the subject.

### Keeping the certificate small

A Q subproof needs only a suffix of its context.
For a variable at de Bruijn index i keep i+1
declarations, for e none. For an application
take the maximum of the two requirements.
For a product keep the maximum of the domain
requirement and the codomain requirement
decreased by one, down to zero. For a lambda
use the product requirement and the decreased
body requirement. This works even if some
earlier declarations occur in types of the
retained variables. The proof states Q for
**every** older prefix. Lookup of the retained
indices is unchanged. Adding omitted older
declarations is just an instance of that
quantifier. Validity is required when using
the final proof to get R.

The local generator shared these subproofs.
It supplied 24,914 instructions, including
the syntax, reductions and proof applications,
for `ok118`. Lean checked Q at g:G and a path
from g ι to the concrete endpoint. The
certificate for ι:I follows immediately from
the same rules. Use soundness and ordinary
subject reduction for the endpoint. The
separate syntactic test of §117 proves that
every reduct of this same endpoint lacks every
R assignment. Asking for this particular
reduct disproves handling. The R judgment
g ι:e itself **holds**. Confusing it with the
endpoint would lose the counterexample.

The 4+6 count is the specific path in the
script. The Lean test uses compatible reflexive
transitive reduction and needs no minimality
or length claim.

## 119. A local Lean check of the exact edge

For **any** set of sorts S, any table P on S
and any e in S with e:e and (e,e,e), the
combined input checked all three conclusions
below. The identity and its type are **literal**
in the two nodes, with the empty context at
both ends.

* Some normal closed g has R type G, is
  [upper](../formal/FrontierResearch/Alternating.lean#L23)
  there, and g ι does not handle e.
* There is an [Edge](../formal/FrontierResearch/Pivotal.lean#L12)
  from (∅,ι,I) to itself.
* Historical EP fails for P.

Here I = ΠX:e.X→X, ι = λX:e.λv:X.v and
G = I→e. This includes ★ and Ω⁺. No
functionality, restriction on the other rules,
or global normalizing hypothesis is needed.

### The extra quantifier in upper membership

The tests range over **all** permitted
renamings and **all** lower argument lists in
the ambient table. One cannot infer success
there just from success in ★.

Replace every sort in a Q proof by e. Map its
variables into an R-valid context by an ordinary
typed substitution. Require each image to pass
every upper list in every future context, at
its substituted lookup. For every such mapping,
the mapped subject passes every lower list,
and a variable or application passes every
upper list as well. We checked this by induction
on Q, retaining the two inductions for the
fields of any product as separate conclusions.
This uses the substitution and list arguments
of [Spines](../formal/FrontierResearch/Spines.lean),
with opposite argument classes for the two
tests. In particular the induction never
assumes that the classes agree.

* At an application, Q makes the operator a
  variable or application. Thus it passes
  upper lists. The mapped argument passes
  lower lists even after a further renaming.
  The mapped product is ordinarily sorted by
  correctness of types at the operator. Thus
  the argument is legal at the domain and
  upper there. Prepend it to the list. The
  reduction on the result type survives
  substitution and changes no test.
* At an abstraction with no input, use the
  domain induction under the current mapping,
  and the body and codomain inductions under
  the fresh variable, as in §116. In particular
  **feed the body's actual type reduction to
  the codomain induction**. With an input its
  lower membership supplies the upper-list
  hypothesis on that image. Ordinary product
  injectivity accounts for arbitrary product
  choices in the list. The application to it
  contracts to the mapped body.
* The sort, product and variable cases are as
  in §116. For the fresh variable use the
  [neutral application lemma](../formal/FrontierResearch/Spines.lean#L99)
  successively. This needs only that each
  upper argument handles its own assignment.

Apply this to the Q proof of §118. Failure
of handling transports in the opposite
direction. If there were an ambient response
at the image of a requested one-sort reduct,
[forgetting sort names](../formal/FrontierResearch/Collapse.lean#L10)
would give a one-sort response. This preserves
R and β, even if the putative response uses
other sorts. It contradicts §118.

The edge now uses exactly the intermediate
class of §116. The proof checked both the
test **before** adjoining the identity and the
failure on G,g,ι afterwards. The endpoints
of an edge are upper and outside lower.
[Collapse under EP](../formal/FrontierResearch/Alternating.lean#L57)
would put them in lower. This gives a second
way to conclude the historical result.

### Test record and boundaries

On 16 December 2026 the combined temporary
input to Lean 4.33.1, one thread, used the
same imports as §117 plus Pivotal. All 23
transitive project sources matched the cache
checkout named in §117. The check used
`lean -j1 --stdin` and returned zero. The
positive proof object `ok118` reported only
`propext`. Each of `Paired115.closedTen`,
`noH118`, `Exact119.upper`, `Exact119.atFixed`
and `fixed119` reported only `propext` and
`Quot.sound`. The last theorem takes just the
two table entries as hypotheses. The endpoint
was not an assumed input. The temporary
combined source was 556,418 bytes with SHA-256
`0e0953d8eb006125179f7cdc4ecf04d16ef6e8bd073ed48a99191f2d0fa1ad36`.
The preliminary endpoint test alone had hash
`7b83d501a16476c3cf39513c926e03f89da7d2f822a8f57a50b03b4f5d72a252`.

The test used temporary source outside Git.
As in §117, this is local evidence. An
independent proof audit, a maintained Lean
source and fresh replay are separate steps.
No publication status has changed.

## 120. The last contraction in a declaration

**One exact β step suffices.** The closed
counterexample M of §117 has an R-sorted
one-step predecessor. Only the declaration
of l changes. This also gives actual negative
inputs to the hidden-product and single-use
tests of [§6](#6-where-the-substitution-proof-stops)
and [§7](#7-a-smaller-place-to-check-in-the-original-r-proof).
The earlier conditional tests remain useful
for distinguishing the two mechanisms.

### Which step?

Use the last row of [§114](#114-the-two-finite-declarations).
Write the six declarations Jargs(Δ,Δ₁) as
Ξ,w:W, with Ξ the first five. Name the body
of H in this row N(w). Put

    A = Π Ξ.Πw:W. (λr:W.N(r)) w
    Y = Π Ξ.Πw:W. N(w)                         = Hᵀ
    Γ⁻ = d:Cᵀ, l:A              Γ = d:Cᵀ, l:Y .

Here N(r) changes only the last variable.
The argument is **the variable at precisely
the annotated type**. There is no conversion
at this redex. A is the fifth intermediate
expression obtained by contracting H on the
six bound variables under J₁(Δ,Δ₁,H).
One contraction in the last field gives Y.
Both are closed and R-sorted at e.

Use F₁ of §115 unchanged in both contexts.
The two closed terms are

    M⁻ = Πd:Cᵀ.Πl:A.F₁     →     M = Πd:Cᵀ.Πl:Y.F₁ .

The left term has type e in R. The right term
has type e in D and **no reduct with any R
type**. The positive derivation is a finite
certificate. For the negative conclusion apply
§117 after inverting the two products. In the
open context Γ this gives the same exclusion
for F₁, including under any fresh extensions.

### Following the failed introduction

The relevant six inputs are
Ω, Ω₁, H⁺, l⁺, S C, S d. Apply H to them to
get T₁, and l to them to get b₁. Let Z be
the result of the first five head contractions
on T₁. The following are positive R judgments
and literal reductions, independently checked
by [hidden.py](../experiments/overnight-identity-r2/hidden.py).

    T₁ →⁵ Z → F₂
    Γ⁻ ⊢R T₁:e       Γ⁻ ⊢R Z:e       Γ⁻ ⊢R b₁:Z
    Γ  ⊢R T₁:e       Γ  ⊢R Z:e       Γ  ⊢R b₁:F₂ .

For the assignments of b₁ use the same six
products in each lookup. Meet the actual
inputs by reducing the product domains,
leaving the entire return in place. In A
the last application in the return is still
present. Substituting the six arguments
therefore gives Z. In Y it gives F₂.
The formation of Z still has the last generic
variable available **before** applying the
lambda to S d. This is why its certificate
does not require a sorting of F₂.

In Γ⁻ introduce λt:e.b₁ at e→Z. Reduce the
input of k in F₁ from e→T₁ to e→Z and apply.
This yields the old formation. In Γ both
the body at a reduced assignment and the
**old product** e→Z are still available.
Yet the introduction is impossible. The
path calculation of §115 gives only reducts
of F₂ as assignments to b₁ or any reduct.
F₂ is again a frame over the two marks.
Thus no such assignment can be sorted, even
at a different sort. This explains the loss
without an assumption that a particular
R inference algorithm is complete.

A finite attempt to infer the failed sorting
directly hit the node limit. That attempt was
inconclusive. The successful certificates
check positive inferences only. The
quantified claim follows from the descent.

## 121. The hidden product and one written use

Use A,Y,d,l from §120. Write b(r) for F₁ with
r in place of l, keeping **d**. Take fresh
variables and set

    I(l) = (λr:A.b(r)) l
    W(l) = (λr:A.e→b(r)) l
    m(l) = λv:W(l).λs:e.v e
    T(l) = Πv:W(l).e→b(l) .

These letters I,W are local to this test.
In both contexts I(l) and W(l) have R sort e.
For the open lambdas use the old formation
under r:A. In the changed context reduce
their **assigned input** A to Y. The result
e is unchanged. The two root steps expose
b(l) and e→b(l) respectively.

In Γ⁻, m(l) has R type T(l). Indeed the
declaration W(l) reduces to e→b(l). The call
v e gets b(l), whose old sorting suffices for
both introductions. In Γ the same expression
has the same type in D, by ordinary context
conversion. Only the declaration of l changed,
by the single contraction of §120.

**No reduct of m(l) has any R assignment in Γ.**
Its only varying field is the annotation W(l).
Even after arbitrary reductions there, the
assignment of v before the call must reduce
from the original W(l). Any product reachable
from W(l) reduces from e→b(l). To see this,
the head lambda must have fired. Internal
reductions before that step can be performed
in all the substituted copies after the step.
Thus the call can only receive a reduct of
b(l), by product inversion and substitution.
The inner introduction would sort one under
the two extra variables. The marks d,l persist
in this extension, contradicting §120. This
rules out the direct historical ending and
any last expansion at T(l). The argument
also excludes a typing of the normal inner
lambda in Γ,v:W(l).

### Answer to the question in §7

The only written occurrence of l in m(l)
is the final argument in W(l). The operator
is l-free and its assigned return **e ignores
the argument**. The application has exactly
that return on both sides of the change.
So the local answer of [§8](#8-can-the-assignment-escape-from-the-argument)
stands. An assignment change cannot escape
through that operand if the operator retains
its exact assignment.

What does pass on is the written application
as a declaration. The lookup of v exposes a
product whose return b(l) is used in the
formation proof for the next introduction.
The proof now has to sort b(l). Inside that
sorting the path of §120 reaches l on the
**function** side of b₁. The affected lambda
there is absent from the written body v e.
This gives a concrete failure of the proposed
test on written argument edges alone. It is
consistent with the stronger test on the
whole derivation, including product proofs.

### The literal outer product of §6

Put L = e→I(l). In Γ extend by

    v:W(l),    k:L→e,    j:Πw:L.B(w)
    B(w) = k (λs:e.w e) .

All these declarations are R-valid. For w:L
the inner return is I(l), with its R sorting.
On the actual input meet W(l) and L at
e→b(l) by reductions. This types j v:B(v)
in R without sorting B(v). The latter is
normal and has no R typing. Indeed inverting
the application would type the inner lambda
just excluded. Any typing of λq:e.j v would
sort B(v), since every assignment of j v is
a reduct of that normal term. Ordinary typing
at e→B(v) follows by converting v to L, with
its sort available. Thus both historical
endings fail here too. Any finite string of
e-identities can delay the meeting on the
I(l) side without affecting this argument.

### Evidence and scope

Run `python3.12 -B experiments/overnight-identity-r2/hidden.py`
from the root. It checks the one step, the
three marked positions, the two intermediate
assignments, both arm formations, the old
single-use proof and the outer application
with 0, 5 and 23 extra identity steps. It also
checks that the unspecialized J₁ declaration
works on the old side and that the test for
a suitable head rejects A. It does not infer
a negative answer from failure to match a
particular type.

A dedicated local Lean 4.33.1 stdin test,
`loss120`, checked the conjunction of the
following for this exact tuple in ★.

* The change under six products is a single
  application of a weakened lambda to the
  newest variable at that same domain.
  Both declarations have the required R sort.
* M⁻ has R sort e. M has D sort e. Neither
  M nor b(l) in Γ has any R-typable reduct.
  Both I(l) and W(l) have R sort e in Γ.
* The old R judgment and the new D judgment
  for m(l):T(l) hold. In Γ every reduct of m(l)
  lacks every R assignment, and Final fails.

The 28,968-instruction positive certificate
includes M⁻ and Y. The final use of the
one-step theorem compares the concrete
declarations in the kernel. A first attempt
to infer this match in the elaborator timed
out. Explicit arguments to the same theorem
worked. The joint test exited zero. Its
conclusion reported only `propext` and
`Quot.sound`. Input SHA-256 was
`d86bcc80a20656a16bbc9f609c3768e41e5ca8ff8ed7a4559de6faf39e10133c`.
The separate j v wrapper and intermediate
assignment explanation are ordinary arguments
with finite positive controls. They are not
part of that Lean conjunction.

The same examples work in any larger table
containing e:e and (e,e,e). Preserve the
positive judgments by using these entries.
Forget sort names in any alleged R recovery
to get one in ★. This direction allows
additional axioms and competing rule outputs.
In particular no unique typing assumption
is needed.

An [independent replay report](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7757366440)
checks the simpler M of §117 by a different
argument. That report concerns the historical
counterexample. It does not certify the exact
edge or this one-step specialization. All
three remain draft work in this branch.

## 122. Regenerating the checked inputs

The [stdin generator](../experiments/overnight-identity-r2/certificate.py)
now reproduces the six **combined** proof
inputs. Each was compared byte for byte with
the temporary input that Lean accepted. The
generator writes no files. It checks the
expected SHA-256 before printing an input.

| Name | Checked question | Bytes | Conclusion |
| --- | --- | ---: | --- |
| `historical` | [Closed F₁](#117-one-finite-obstruction-and-a-local-lean-test) | 332,862 | `noEP117` |
| `edge` | [Fixed identity](#119-a-local-lean-check-of-the-exact-edge) | 556,418 | `fixed119` |
| `hidden` | [One changed field and one use](#121-the-hidden-product-and-one-written-use) | 774,116 | `loss120` |
| `normal` | [Closed normal target and both hidden steps](#123-one-contraction-to-a-closed-normal-counterexample) | 990,076 | `normal123`, `normalClosed123` |
| `three` | [Single-use identity in three steps](#127-the-three-steps-and-the-two-endings) | 617,471 | `three127` |
| `bare` | [Normal term with one bare operand](#131-one-bare-operand-in-a-fully-normal-subject) | 997,015 | `bare131` |

From the checkout root, check generation only
with the following commands. Python 3.12 needs
no additional packages.

```sh
python3.12 -B experiments/overnight-identity-r2/paired.py
python3.12 -B experiments/overnight-identity-r2/hidden.py
python3.12 -B experiments/overnight-identity-r2/fast.py
python3.12 -B experiments/overnight-identity-r2/retention.py
python3.12 -B experiments/overnight-identity-r2/bare.py
python3.12 -B experiments/overnight-identity-r2/layers.py
for test in historical edge hidden normal three bare
do
  python3.12 -B experiments/overnight-identity-r2/certificate.py "$test"
done
```

For a kernel check, use the [pinned Lean](../formal/lean-toolchain)
with compiled imports from this revision.
All tests use FrontierResearch.Pair and
FrontierResearch.Spines. Both edge and three
use FrontierResearch.Pivotal. The three and
bare tests use FrontierResearch.TwinStream.
The normal and bare tests also use
FrontierResearch.ExtraArgument.Fixed.Normal.
The normal test adds FrontierResearch.Thin.
Choose a single test. This command assumes the usual Lake
output directory. If using an existing
matching cache elsewhere, give its absolute
`lib/lean` directory as LEAN_PATH instead.

```sh
set -eo pipefail
test=bare
python3.12 -B experiments/overnight-identity-r2/certificate.py "$test" --emit |
  (cd formal && LEAN_PATH=.lake/build/lib/lean LEAN_NUM_THREADS=1 lean -j1 --stdin)
```

Look for a zero exit status and the named
conclusion with just `propext` and `Quot.sound`.
The Lean input generates shared syntax from
the actual witness, checks the positive proof
against explicit types, and applies the
universal negative proof to those same terms.
The generator supplies untrusted proof terms
to ordinary theorem declarations. The
Python digest comparison alone checks no
mathematics. There is no change to the
library, its axiom inventory or its build.

These tests used existing imports. A fresh
rebuild and independent replay of these
particular inputs remain outside this draft.
The independent report in §121 concerns a
different implementation of the historical
test. The repository's general infrastructure
checks do not invoke these targeted tests.

## 123. One contraction to a closed normal counterexample

**16 December 2026.** Even if the target is
closed and **β-normal**, historical EP fails.
The predecessor below has exactly one redex.
The variable whose declaration changes
occurs once in the normal body. This strengthens §120 and also
settles the normal test of [C103](../research/claims/C103.md)
for the indicated tables.

### The terms

In this section let C and H be the **normal
forms** of Cᵀ and Hᵀ from §114. These two
letters name types here. To form the six
arguments α in d:C,l:H, take the normal forms
of the arguments of b₀ from §113, separately.
In the notation of §114 these arguments before
normalization are

    Δ, Δ₁, H_program, l, S C_program, S d .

The two programs here are the original lambda
terms. This definition only normalizes these
finite open expressions. It never asks for a
normal form of the result of the six calls.
In particular α₄ is l and α₆ is in P(d) of
[§117](#117-one-finite-obstruction-and-a-local-lean-test).

Write C as ΠΞ.Πw:W.N(w), where Ξ lists the
first five binders. Define

    A = ΠΞ.Πw:W. (λr:W.N(r)) w
    K = ΠΞ.Πw:W. (e → N(w)) → e

    b(v) = Πk:K. k α (λt:e.v α)
    Q(X) = Πd:C.Πl:H.Πv:X. b(v) .

Use fresh names, with k α and v α denoting
six applications each. The argument list does
not mention v. Compare the duplicated list
in the [question of C103](../research/claims/C103.md#two-closed-normal-expressions-for-one-input).
Here v is local. The actuals can use d and l.

### Proof

1. The finite certificate below gives
   **R ⊢ Q(A) : e** in the empty context.
   More explicitly, put Γ⁻ = d:C,l:H,v:A
   and Γ = d:C,l:H,v:C. Write Y for N with
   α substituted for all six binders. Let Z
   be the same substitution in (λr:W.N(r)) w.
   The last step Z → Y is a root contraction.
   The call v α gets Z in Γ⁻ and Y in Γ. The
   actuals match the six domains by reducing
   the assignments on the two sides of each
   application. The generic last variable in
   the lambda of Z still permits an R sorting
   of Z in both contexts. Thus in Γ⁻ introduce
   the lambda at e → Z and reduce its type to
   e → Y to supply k α. No sorting of Y is
   needed for this reduction.
2. Change A to C under the third product.
   Ordinary subject reduction gives
   **D ⊢ Q(C) : e**. The only redex in Q(A)
   was this final-field application. All of
   Q(C), including every annotation, is normal.
3. Both C and H pass the suitable-declaration
   test of §117. If b(v) had an R assignment
   in Γ, invert its product and final application.
   Inverting the supplied lambda gives a typing
   of v α and a sorting of its assigned type
   under k,t. Every assignment of v α reduces
   from Y by projection of C. The head, fourth
   and sixth arguments of the frame Y have the
   required paths from l or d, since α₄ and α₆
   do. Thus §117 forbids the sorting even in
   this extension. Inversion of the three outer
   products now rules out **every** R assignment
   of Q(C). Both possible endings fail.

The positive part uses the construction in
[hidden.py](../experiments/overnight-identity-r2/hidden.py)
and the `normal` certificate of
[§122](#122-regenerating-the-checked-inputs).
It checks Q(A) directly. No R typing of a
normalized term was inferred by assuming
subject reduction for R.

### Consequence for round six

For each natural number ℓ, the universal
[Six test](../formal/FrontierResearch/TwoActualFinal.lean#L15-L17)
fails in ★ and in Ω⁺. More generally take
e:e and both (s,e,e) and (e,s,e) for every
sort s, the hypotheses of
[NormalTelescope.Rules](../formal/FrontierResearch/NormalTelescope.lean#L13-L14)
and [ContextInput.Rules](../formal/FrontierResearch/ContextInput.lean#L13-L15).
The example itself only needs e:e and (e,e,e),
by the sort-forgetting argument in §121.
[PrincipalSupply.closedSort](../formal/FrontierResearch/PrincipalSupplyCriterion.lean#L41-L49)
would give Q(C) an R sorting. More precisely
[moveToSix](../formal/FrontierResearch/PrincipalSupplyFinal.lean#L44-L57)
applies with source and target both Q(C),
using normality, the reflexive reduction and
the exclusion in step 3. It gives an eligible
pair with **no R-sorted reduct after round
six**, for each ℓ. This uses an existing
implication. It does not identify Q(C) with
that pair, locate a first failing round or
bound the size of a smallest example.

## 124. Two redexes in the hidden product

Use [§123](#123-one-contraction-to-a-closed-normal-counterexample).
The new prefix Γ = d:C,l:H,v:C is R-valid
and **all its declarations are normal**.
Form the two terms

    I = (λr:A.b(r)) v              → b(v)
    W₀ = (λr:A.e → b(r)) v         → e → b(v) .

Each has R sort e in Γ. Both right sides
are normal. Neither has any R typing. In fact
**every proper reduct of either left side
has no R typing**. These are the exact inputs
of the [second C068 test](../research/claims/C068.md#the-two-restricted-tests).
They work also with the old distinguished
sort of Ω in [§6](#6-where-the-substitution-proof-stops).

To prove the assertion, write t(r) for
either body. The old formation of b under
r:A supplies the lambda, and reducing the
assigned input to C suffices to apply it to v.
The exclusion for b(v) is §123. For the
arrow invert the product and drop the unused
binder by [strengthening](../formal/FrontierResearch/Thin.lean#L116-L131).
There are exactly two redex occurrences.

* The root step gives t(v).
* The step in A gives (λr:C.t(r)) v. Even a
  typing of the operator would type t(r) in
  the extension by r:C. Substitute the variable
  v at its **exact** declaration to recover
  a forbidden typing of t(v). The sole
  remaining step is the root step.

This count is sharp for **loss at the root**
of an R-typable application (λr:D.u) a.
If the only redex is the root, D is normal.
By application and lambda inversion the
domain used in the application reduces from D.
It must be D itself. Hence a has its exact
required assignment and the body typing
survives substitution. In fact any such loss
requires a redex in **D**, regardless of the
other fields. The count concerns the subject
of this form. It does not count redexes in a
derivation or assert a minimum for arbitrary
subjects.

### The role of the one argument

Let m = λz:W₀.λs:e.z e and T = Πz:W₀.e → b(v).
In Γ⁻ we have m:T by R. In Γ ordinary context
conversion gives m:T by D. The only free use
of v in m supplies an argument to an operator
with constant assigned result e. The same
argument still works at that exact result.
The first failed sorting is reached by following
the annotation through z **and then the proof
of formation** for the inner lambda. Inverting
the call z e forces the normal b(v), which
cannot be sorted. Section 121's argument
applies even if W₀ has been reduced first.
In this instance the exclusion of both proper
reducts of W₀ also follows directly above.
Thus there is no R assignment to any reduct
of m in Γ. This answers [§7](#7-a-smaller-place-to-check-in-the-original-r-proof)
with a normal new context, a normal body b
and one use of v even in b. The local
exact-return lemma remains valid.

### Check and limits

The joint Lean 4.33.1 test `normal123` in ★
checks the two closed subjects, the change
under six binders, normality of Q(C), the
ordinary judgment and the failure of Final.
It checks the R sorting of each arm, failure
at every reduct unequal to that arm, and the
old, ordinary and negative judgments for m.
The final `normalClosed123` states

    ∃ t, NF t ∧ D sys [] t star ∧ ¬ Final sys [] t star .

Here NF is the library's
[normality predicate](../formal/FrontierResearch/ExtraArgument/Fixed/Normal.lean#L14-L20).
The positive certificate has 43,181 instructions.
The check ran on one thread using existing
imports. All 79 project sources in the import
closure matched the cache checkout named in
§117. After correcting a generator namespace
error the test exited zero. `normal123` and
`normalClosed123` reported only `propext` and
`Quot.sound`. `last123` used no axioms.
The combined input has SHA-256
`9b38d4e368f1796aad8a71b870258d639bbedf1d6d780205b844e3fd8f107dbb`.

The redex counts, use counts and comparison
of Z and Y are direct syntax checks in
[hidden.py](../experiments/overnight-identity-r2/hidden.py).
The lower bound, transfer to larger tables
and consequence for Six are ordinary
arguments. This test covers neither an
independent replay nor a library release.
The [independent integration on main](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7757924659)
concerns the earlier paired-return proof.
The historical and printed judgments remain
[distinct](../research/problem.md).

## 125. The exact loop in three single steps

**16 December 2026, draft.** Fix any specification
with e:e and (e,e,e). Write I = ΠX:e.X → X,
ι = λX:e.λy:X.y and G = I → e.
There is a closed normal g = λp:I.M with **one**
occurrence of p, with R type G and upper at G,
such that

    g ι → M[ι/p] → M₁ → M₂ .

The first three terms have R sort e. The last
is normal, has ordinary sort e, and has **no**
R type. This gives the precise
[C033](../research/claims/C033.md#2-two-classes-of-arguments)
self-loop at (∅,ι,I) of #137. In this example
each nonfinal term has exactly one redex.
[§128](#128-why-two-steps-cannot-suffice) proves
the minimum under the stated single-use
restriction. The new upper proof needs more
than the sufficient Q certificate of §118.

### A normal family with two parameters

Use C,H,α of [§123](#123-one-contraction-to-a-closed-normal-counterexample)
and L for the six binders of C. Write z for
the six formal variables. The normal form of
the **program** C of §114 is u = λL.N(z),
where C = ΠL.N(z) here. Set

    T = ΠL.e                     a = λv:C.v
    D(f) = C → ΠL.f z            K(f) = ΠL.(e → f z) → e
    E(f,y) = Πd:C.Πl:H.Πv:C.Πk:K(f).
                  k α (λt:e.(y v) α)
    Z = Πf:T.Πy:D(f).e           P = λf:T.λy:D(f).E(f,y)
    X = D(u)                     Y = C → C .

In K and D, f z means six applications. In
E use the list α at d,l. In particular α
mentions neither y nor v. Take the generic binders and the open terms
in normal syntax.
X itself is an instance. It reduces to Y
by six contractions under products.

The finite positive certificate gives the
following Q judgments, with Q as in §118.

    u:T        a:Y        Y:e        P:Z
    q = λp:I.p Z P u a   : G .

Indeed the argument u supplies the first
parameter of P at its exact type. In q the
assignment after u can reduce from X → e
to Y → e before accepting a. Inverting the
certificate for P and substituting u exactly
gives the R judgments

    ⊢ X:e            y:X ⊢ E(u,y):e .

### The bad instance

Let M* = E(u,a). It is the result of five
head contractions on q ι. **No reduct of
M* has any R assignment in any context.**
The proof does not assume that reducing a
typed expression preserves R.

Invert the four products. The operator k α
cannot reduce to a lambda because k is a
variable. The final argument still has its
introduction. Its body starts with the head

    (λv:C.v) v

and then the six arguments. Before and after
the root contraction this head cannot become
a lambda. Before contraction every assignment
reduces from C by lambda and variable inversion.
After contraction the assignment reduces from
the lookup of v. That lookup may have had its
declaration reduced. It still comes from a
suitable C. In both cases §117's projection
argument applies. More explicitly, invert each
application and append the **original** argument
to the projection list. A reduction in the
argument can be made in all its copies after
substitution. The fourth and sixth inputs are
paths from l and d. Thus the resulting assignment
reduces from a forbidden frame. The sorting
premise for the lambda gives the contradiction.

This is where the generic and actual second
arguments differ. The generic y v can have the
unexposed type ΠL.u z. The concrete a v is
already committed to C, even if the identity
application is left untouched.

### A concrete input to C100

Assume also both mixed rule families of §123.
Use the [inner telescope](../formal/FrontierResearch/TwoActual.lean#L17-L22)
f:T,y:D(f), the normal expression E(f,y), and
[the supply](../formal/FrontierResearch/NormalTelescopeSupply.lean#L13-L16)
(u,a). The telescope is normal and R-valid by
the Q formation of Z in the displayed proof
for P. Both actuals are closed and normal.
The first has type T. The second has type Y
with X ↠ Y. These are exactly the two required
assignment comparisons.

For **this** input M* is the simultaneous
instance. It has no sorted reduct, so cofinality
already fails at the reflexive request.
[Input.narrow](../formal/FrontierResearch/TwoActualLoss.lean#L54-L65)
makes the outer pair eligible for every
padding length. By [Input.data](../formal/FrontierResearch/TwoActualFrame.lean#L48-L53)
and [firstFive](../formal/FrontierResearch/ClosedReturnFixed.lean#L60-L68)
its [sample](../formal/FrontierResearch/TwoActualSuffix.lean#L60-L62)
keeps R sort e in rounds 0–5. By
[Input.sixLoss](../formal/FrontierResearch/TwoActualLoss.lean#L16-L19)
it has no R-sorted reduct at round six. This
identifies a first failing **complete development**
for C100. The three and five counts for g and
q count individual contractions of different
expressions.

## 126. Keeping the exact type at a fresh input

Here is the extra fact that makes the three
steps possible. It also gives a test on the
stored sorting proofs in [§7](#7-a-smaller-place-to-check-in-the-original-r-proof).

**Lemma.** Use any specification, with no
functionality, normality or diagonal rule
hypothesis. Let Δ be R-valid, U and y fresh,
and suppose

    Δ,U:e,y:U ⊢R t:U          t does not reduce to y
    Δ ⊢R X:e       Δ ⊢R Y:e       X ↠ Y       Δ ⊢R a:Y .

Then Δ ⊢R t[X/U,a/y]:X. No reduction of the
instantiated subject is required.

**Proof.** Use lookup in valid contexts, pushing
weakening up to the variables by renaming.
Extend the substitution σ under any number of
binders by variables at the exact substituted
declarations. Induct on each original R proof
m:B. The answer for mσ is exact at Bσ with
one possible exception.

* In the exception B is literally ΠΞ.U for
  a list of n binders, possibly empty. We
  have mσ at Π(Ξσ).Y with Y weakened under
  the binders. And m supplied with **any**
  n arguments reduces to y. More precisely
  this holds after any further raw substitution
  on the original expression, with the image
  of y as the result.
* Simultaneously, if the **subject** is ΠΞ.U,
  it can be changed to Π(Ξσ).Y at the exact
  substituted assignment. For n = 0 lookup
  of U has type e, and Y:e is given. In the
  product case use the exact domain sorting
  and this second induction statement on the
  codomain. This preserves the original product
  rule even with competing rule outputs.

The variable y supplies the exception of length
zero. Other variables and sorts have exact
images. Assignment reduction preserves an
exception, since all its products persist and
U is a variable. The same reductions in the
domains work with Y at the end. For product
formation both premises return literal sorts,
so neither can be exceptional.

At a lambda the product premise supplies the
exact product sorting and thus the extension.
An exact body answer suffices immediately.
An exceptional body adds one binder to the
exception. The simultaneous statement for
the **product premise** sorts the altered
product. To check the claim about arguments,
contract the first one and use the body
statement with that argument substituted.

At an application reduce the assigned input
of the function to the recovered argument
type. This is possible also for an exceptional
argument since X ↠ Y. An exact operator gives
the exact result, as in §8. An exceptional
operator has at least one product. Its input
is unchanged. Substitution of the written
argument into its return removes one product
and preserves the terminal change. Prepend
the argument to verify the reduction to y.
These cases prove both statements. At type U
the exception forces t ↠ y by using no
arguments and the identity substitution. ∎

**Why a lower input cannot copy here.**
Let p be any permitted lower argument at I in
an R-valid Δ, allowing conversion to I. Supply
fresh U:e and y:U. Both are upper by neutral
variable safety. Thus p U y handles U in
Δ,U:e,y:U. Every request has a further
reduct t with R type U since U cannot reduce.

If p U y ↠ y, use raw substitution of G and
q from §125 to obtain p G q ↠ q. All three
of G, q and ι are upper at e, G and I,
respectively, by §119 and weakening. In
particular the certificate for q uses only
the **sufficient** test of §118. Hence
p G q ι must handle e. Request its reduct
M* via q ι. Section 125 excludes any R
response even under Δ. Thus p U y cannot
reduce to y, and neither can t. Applying
the lemma at X,Y,a of §125 gives

    Δ ⊢R t[X/U,a/y] : X .

The variable test really is needed. With
t = y the requested answer would be a:X.
The assignment of λv:C.v must reduce from
C → C, a normal product. X has the six
extra applications and differs from Y.
Thus a:X fails here.

## 127. The three steps and the two endings

This instantiates [§49](#49-three-steps-in-an-arbitrary-context)
with a closed supply. It uses the predicate
idea of [C107](../research/claims/C107.md)
with the last two arguments exchanged. Keep
the data from §125 and put

    B = ΠU:e.Πy:U.(U→e)→e
    ρ(t) = λU:e.λy:U.λF:U→e.F t
    J(r) = Πk:B→e.k r

    D₁(b) = e → b                D₂(b) = (e → b) → e
    w = λk:Z.k u a
    Lⱼ = λr:B.Πs:Z→e.
            s (λf:T.λy:D(f). r (D(f)) y (λz:D(f).Dⱼ(E(f,z)))) .

In ρ, t is an open term under U,y, weakened
past F. In particular put tₚ = p U y.
Define

    m(h) = λd:e.h L₁ w e
    N(h) = h L₂ w m(h)
    W(t) = Πh:J(ρ(t)). N(h)
    g    = λp:I.W(tₚ) .

All these definitions insert the indicated
syntax without adding applications of the
abbreviations. The only p in g is inside
**the argument of F**. Its result type e
ignores the argument. In particular N(h)
contains no p.

### The sorting that works

The closed normal Lⱼ and w have Q types
B → e and Z → e. In w the second domain can
reduce from X to Y. First take a variable
r:B, then h:J(r). The two assigned results
obtainable for h Lⱼ w are

    r X a (λz:X.Dⱼ(E(u,z))) .                                 (127)

Indeed h Lⱼ gets Lⱼ r. Open the product and
apply to w, then reduce the assignment by
feeding u and a to the two binders. Stop at
the variable head with the original X.
This is a choice of reductions, with **no**
sorting assumption on the specialized result.

In any R-valid Δ, let t have R type U under
U:e,y:U. Put t* = t[X/U,a/y]. Suppose t*:X
in R. Then W(t) has R sort e in Δ. Form ρ(t)
and J(ρ(t)). Substitute ρ(t) exactly for r
in (127), leaving h fresh. The assignments
reduce to Dⱼ(E(u,t*)). By §125 and exact
substitution, E(u,t*):e in R. Thus h L₁ w e
gets E(u,t*), m(h) gets D₁(E(u,t*)), and
h L₂ w accepts it, giving N(h):e.

Under p:I this works with t = p U y. To type
p X a reduce the input of p X from X to Y
and retain X as the return. Hence g:G in R.
On supplying ι there are exactly three steps

    g ι → W(ι U y) → W((λz:U.z) y) → W(y) .

The first W has the same proof with p = ι.
For the middle W, (λz:X.z) a has R type X
by the same input reduction. All unchanged
fields are normal. In particular, the final
W(y) is closed and normal. Ordinary subject
reduction gives it D sort e.

### Why every lower test succeeds

For any lower p renamed into a permitted
context, contract g p to W(p U y). Under
any reduction of this product, only p U y
can change. The other fields are fixed,
including the variable-headed applications.
Reduction of a weakened term comes from
a reduction before weakening. This follows
by pulling each parallel step back along
renaming. The [fresh-input lemma](#126-keeping-the-exact-type-at-a-fresh-input)
therefore gives a further t with both
typings required by the preceding paragraph.
This repairs the requested reduct at e.
Handling of a reduct implies handling of
the original expression by joining requests.
No general subject reduction for R is used.
A test with no supplied argument succeeds by
normality and the R proof of g. After one
argument the result is a sort, so no more
arguments can be supplied. The product and
conversion clauses are those of §119. This
proves that g is upper.

### Why the identity fails

Use h:J(ρ(y)). Every R assignment of h L₁ w e
reduces from M*. Two product exposures matter.

1. Every assignment to h L₁ reduces from
   L₁ ρ(y), by projection from the literal J.
   The first product has input Z → e.
2. Supply w to its codomain. Weak-head
   evaluation supplies u,a, then the head
   ρ(y) returns its continuation applied to
   **a itself**. The first product is e → M*.

The [head factorization lemma](../formal/FrontierResearch/TwinStream.lean#L42-L49)
places every product exposure below the one
displayed at each stage. Substitute w, then
e, in the corresponding codomains. This covers
all intermediate assignment reductions. In
particular one may not stop at a preferred
sorting of an application before it exposes
the second product.

If m(h) had an R assignment, invert the lambda
and its required product. Substitute e for
the unused d in the body and in its sorting.
This sorts a reduct of M*, contradicting §125.
Application and product inversion now exclude
every R assignment of W(y). Hence there is
neither the direct R ending nor an R premise
for a final expansion. Also g ι does not
handle e. As in [§116](#116-the-closed-normal-input-at-the-exact-identity),
adjoin just the upper g to the lower class.
The identity still passes. Adding the identity
itself then permits the failing list G,g,ι,
giving the self-loop.

This answers the hidden-product question in a
second form. The visible F still has result e
after the change. A later use of the **written
argument** inside the type of h forces a
different result on the function side in
the sorting of m(h). Counting only the
argument edges leading to F cannot detect it.

### Exact local check

The [three-step script](../experiments/overnight-identity-r2/fast.py)
constructs these expressions, checks one
occurrence of p, verifies the positive stages,
counts all redex occurrences and checks the
stops of (127). An early shape check expected
k alone in E. The actual operator is k α.
The corrected proof uses that a variable
applied to any number of arguments cannot
become a lambda.

On 16 December the [input named three](#122-regenerating-the-checked-inputs)
to Lean 4.33.1 checked `three127`. This is a
single theorem over arbitrary ambient tables
and sort universes, assuming just the diagonal
axiom and rule. It proves rigidity of g,
R typing and upper membership, the reductions
and positive R stages above, rigidity, D
sorting, exclusion of any R type of any
reduct and failure of Final at the endpoint,
failure of handling, and the exact edge.
The derivation of (127) and the two weak-head
bounds use the same concrete terms. The
positive part used 26,039 instructions. All
30 project sources in the import closure
matched the existing checkout of §117.

The combined test exited zero. The six
intermediate axiom reports and `three127`
reported only `propext` and `Quot.sound`.
SHA-256 of the 617,471-byte input was
`47ba92a71c55221129b25fb3a8b48e2d5e612940e49a87eecd7c8d78bc8356a6`.
The theorem uses reflexive transitive Red.
Single-step counts and normality in the
syntactic sense are checked on the written
syntax. The C100 consequence and the minimum
proofs below are separate mathematical
deductions. The test used existing imports
on one thread. No new maintained Lean file,
fresh rebuild or independent replay of this
new witness is claimed.

## 128. Why two steps cannot suffice

Count individual compatible β contractions
including in annotations. Fix e:e and (e,e,e).
Among closed normal R functions λp:I.M of
type G with at most one written occurrence of
p in M, **three** is the least distance from
g ι to a subject without R sort e. Requiring
that g also be upper and that the endpoint be
normal with no R typing gives the same answer.

The example attaining three is §127. For the
lower bound, lambda inversion supplies M:e
in p:I. Indeed its assigned body type reduces
to e. Exact substitution gives M[ι/p]:e in R.
This is the only initial step. The only
possible next step comes from a subterm p A.
There is at most one such innermost application
since M is normal and p occurs at most once.

Here is the reason that step preserves the
sort, even in a dependent declaration. In open
syntax require every occurrence of the free
p to be in a block p A. Erase that block to
λx:A′.x, with A′ the recursively transformed
argument. Everywhere else act structurally.
Freshen all binders first. A larger application
of the block is an ordinary application.
There is no restriction on how many blocks
occur in a type or a proof.

* This syntax is closed under substitution
  for variables other than p, and under β.
  The transformation commutes with such
  substitutions, for transformed actuals.
  It sends β steps to reductions. At a block
  the head p cannot contract, and a step in
  A is copied in the annotation. At an
  ordinary redex use substitution. Renaming
  under binders gives the same statements.
* For any R proof with such a context after
  p:I and such a subject, its assignment also
  has this syntax. Induct on the proof using
  lookup and admissible renaming for weakening.
  At p A group the prefix with its operator
  proof. The only assignment to p is I, so
  one has A:e and the result A → A up to
  reductions. At a longer application use
  the operator induction, product inversion
  on syntax, and substitution. At a lambda
  obtain the codomain from the body induction
  **before** inspecting the product proof.
  The resulting product subject thus has the
  required syntax. The sort and remaining
  cases follow by lookup or reduction closure.
* Induct again, assuming the transformed
  context is R-valid and dropping p from it.
  Obtain the **exact transformed assignment**
  for the transformed subject. At p A the
  transformed argument has sort e. Introduce
  λx:A′.x at A′ → A′, using (e,e,e), and
  follow any assignment reductions. For all
  other applications use the two transformed
  premises and substitution. At a product,
  the domain sorting gives the valid extension.
  At a lambda use the transformed product
  sorting first to get that extension. The
  body proof gives its exact codomain. The
  other cases use lookup, axioms and the
  transformed reductions.

With one use the result is precisely the
second reduct after supplying ι. Thus the
second step never suffices. This proof also
shows why a test of just one contraction at
an unrelated application, as in §124, would
give a different count.

### The stricter Q test

For Q of [§118](#118-the-ten-step-test-at-the-identity),
in ★ under the same one-use and normality
conditions, the least distance is **five**.
For the additional lower bound use the same
argument with each of these blocks in turn.

    p A f                   ↦ f′
    p A (λx:D.b) a          ↦ b′[a′/x] .

The second line requires a syntactic lambda
in that position. Both block forms are closed
under substitution away from p and under β.
In the second case the lambda head persists
under internal reductions. Reducing a copied
argument after the transformation may need
several steps, or none. Thus reduction still
maps to reduction. The shape induction for
assignments groups the displayed prefix at
p. All its displayed components are guarded
in the stated sense.

At the first block, Q gives A:e with A normal.
Thus p A has exactly A → A, f has A, and the
assigned result is A. In the second block Q
must type the lambda at A = Πx:D.B, since
the assignment of p A (λx:D.b) cannot have
changed from the normal A. Its next argument
therefore has **exactly D**. The transformed
body has assignment B′ by induction. Exact
R substitution gives B′[a′/x], and the final
Q assignment reduction transforms as above.
The other rules produce R conclusions, so
a new redex in the transformed subject is
allowed.

If the third step exists, it leaves f in
place of p A f. If a fourth exists,
the returned term must be a lambda with at
least one following argument, since all other
syntax was normal. This is exactly the second
block. Consequently R sort e survives through
four. At a **second** argument to that lambda
the specialized domain may already have
reduced. This is where the proof stops.

### A sharp example for Q

The auxiliary q from §125 suffices for loss
at five. The following variant also makes the
endpoint normal. Use the generic six binders
of C from §123. In [§114](#114-the-two-finite-declarations)
the third and fourth are h:J(p₀,q₀) and
l:J₁(p₀,q₀,h). Denote the last two by v,w.
Write B(h,l,v,w) for the **normal** return
of C on these generic binders, keeping p₀,q₀
implicit. Put

    V = Πh:J(p₀,q₀).Πl:J₁(p₀,q₀,h).e
    F = λh:J(p₀,q₀).λl:J₁(p₀,q₀,h).B(h,l,v,w)
    A(p) = Πj:e→e.ΠL.j (p V F h l)
    r₁ = λx:e.x               r₂ = λx:e.(e → x) → e
    g₅ = λp:I.Πd:C.Πl:H.Πz:A(p).
                   z r₂ α (λs:e.z r₁ α) .

Use normal syntax for each domain. In F the
last two parameters v,w come from L and their
declarations omit h,l. The two arguments h,l
following F in A(p) are those of L. The finite
Q check in [fast.py](../experiments/overnight-identity-r2/fast.py)
succeeds for g₅:G. It normalizes the result
of each neutral application on the type side
and checks both the domain match and every
introduction's product.

The five steps supply ι, consume V and F, then
consume h and l. Under j the return becomes
j B(h,l,v,w). The sole remaining demand at the
inner lambda is now to sort some assignment
of z r₁ α. All such assignments reduce from
r₁ applied to the frame B[α/L]. Any reduct
of this application either retains the identity
and must type a reduct of its operand, or has
contracted to a reduct of that operand. Both
are excluded by §117. The whole endpoint is
normal. Ordinary typing follows by reduction.
The Q criterion of §119 gives upper membership
and hence the corresponding exact edge.

The two lower bounds concern these specified
input classes. They do not count the length
of any proof, do not cover several occurrences
of the changed input, and give no lower bound
on arbitrary historical counterexamples.
The following section removes the restriction
on the number of uses.

## 129. Repeated uses and a necessary mismatch in a product proof

**16 December. Ordinary proof.** The single-use
restriction of [§128](#128-why-two-steps-cannot-suffice)
can be dropped. We also get a necessary
condition on **every** proof witnessing the
three-step minimum. This locates a hidden use
of the argument in [§7](#7-a-smaller-place-to-check-in-the-original-r-proof)
even when its position in the original proof
is unknown.

Use any table with e:e and (e,e,e), and I, ι,
G of [§125](#125-the-exact-loop-in-three-single-steps).
Let g = λp:I.M be closed and β-normal with
R type G. The number, depths and positions of
the occurrences of p are arbitrary. Invert the
lambda and reduce the body assignment to e to
obtain an R proof of M:e under p:I. Work in
the equivalent presentation with lookup in
valid contexts. Weakening can be pushed to
lookup and axioms by renaming. In particular
there are no extra declaration proofs at an
otherwise unused weakening step.

Consider two tests on such a proof, including
all the sorting premises for introductions.
Use fresh names throughout.

1. At each application rule for **p A f**,
   write its operator premise as
   p A : L → B. Require L ↠ B.
   This notation is justified by projection
   from I. Necessarily A ↠ L and A ↠ B.
   The return cannot depend on f.
2. At each application rule for
   **p A (λx:D.b) a**, write its operator
   premise as p A (λx:D.b) : Πx:H.K.
   Require H ↠ D.

The tests inspect the actual premises of
the chosen proof. In particular B is the
return **before** any final reductions of the
assignment of p A f. They make no assertion
that these comparisons are decidable.

**Theorem.** All reducts of g ι retain R sort
e through the following numbers of single
steps, including the first step at g.

| A proof of M:e is available | Through step | First possible loss |
| --- | ---: | ---: |
| R | 2 | 3 |
| R passing test 1 | 3 | 4 |
| R passing both tests | 4 | 5 |
| Q in ★ | 4 | 5 |

The bounds are sharp even requiring g to be
upper and the failing endpoint to be normal
with no R typing. For Q, every subject is
normal and the application assignment may
reduce as in [§118](#118-the-ten-step-test-at-the-identity).
Its direct R proof passes both tests. In
test 1 the written A is normal, so L = B = A.
In test 2 the lambda must have type A, the
product with the written domain D. Hence H = D.
The Q examples also transfer into R in any
of the indicated tables by using the two
given entries. The witnesses are in §130.

### A map that also acts on stored types

For j = 1, 2, 3 define Φ = Φⱼ on **all**
expressions with distinguished free p.
Send p to ι and otherwise act structurally,
except for the following clauses at the
root. Use exactly the lines numbered at
most j. Inspect the input syntax, before
doing any transformations. Stars on the
right mean recursive images.

    1    p A                    ↦ λx:A*.x
    2    p A f                  ↦ f*
    3    p A (λx:D.b) a         ↦ b*[a*/x]
    3    p A p a                ↦ λx:a*.x

These rules match a whole expression. For
a longer application recurse first on its
operator. For example the third line does
not fire just because f* is a lambda.

A **partial image** may choose the ordinary
structural application at any of these
nodes. Otherwise use the same formulas
with partial images in place of the stars.
Always replace every free p by ι. In the
third line take one partial image of a
before substitution. Write Pⱼ(t) for this
set of images. It contains Φⱼ(t). The sets
increase with j.

Three facts hold for raw syntax, without
typing or normality.

* Φ(t) Φ(u) ↠ Φ(t u). This is equality or
  one contraction, including when the
  returned function in the last line is ι.
  Thus every partial image of t reduces to
  Φ(t), by induction using compatibility and
  substitution in the displayed clauses.
* For x distinct from p,
  Φ(t)[Φ(u)/x] ↠ Φ(t[u/x]). At a structural
  application use induction and the preceding
  fact. At a special clause its pattern is
  stable under the substitution. Use induction
  on the retained parts, interchanging the
  two substitutions with fresh binders in
  the lambda clause. The other constructors
  commute directly. Equality would be too
  strong, for example at t = x e and u = p.
* If t ↠ v then Φ(t) ↠ Φ(v). A root redex
  has a written lambda, so use the substitution
  fact after contracting. At a structural
  application lift the internal steps and use
  the first fact, since a new pattern could
  appear. At a special clause the head p
  cannot fire. The written lambda or p in
  line 3 persists. Each inner step is ignored
  or copied to the retained parts, possibly
  in several copies after substitution.
  Binders follow by compatibility.

### Transport of a complete proof

Fix j. For j ≥ 2 assume test 1 and for
j = 3 assume test 2 as well. Take a proof
under p:I with an arbitrary suffix. More
generally the same argument works with
an R-valid prefix before p. Use any R-valid
replacement context omitting p in which
each remaining lookup reduces to the Φ
image of its old lookup. For every proof
node m:T, in the corresponding replacement
context, we obtain

    s ∈ Pⱼ(m)    implies    s : Φ(T) in R.                  (129)

Prove this by induction on the proof. At p
use ι:I. At another variable reduce the new
lookup. Axioms are unchanged. Assignment
reduction follows by the third fact.

At Πx:A.B sort the chosen partial domain A′
at the same sort. Its extension is valid
and A′ ↠ Φ(A), so apply induction to the
chosen codomain and use the original product
rule. At λx:A.b first use induction on the
product premise, choosing **Πx:A′.Φ(B)**.
Its sorting gives the valid extension.
There the chosen b′ has type Φ(B), so the
lambda has the displayed product. Reduce
its domain to Φ(A).

At a structural application the operator has
type Πx:Φ(A).Φ(B) by induction. The chosen
argument a′ has type Φ(A). Its use gives

    Φ(B)[a′/x] ↠ Φ(B)[Φ(a)/x] ↠ Φ(B[a/x]) .

It remains to justify the choices in the
four displayed lines.

* For p A the input is A:e because I is
  normal. Type λx:A′.x at A′ → A′ using
  the diagonal rule. Reduce both fields to
  Φ(A).
* For p A f, induction gives f′:Φ(L).
  By test 1 this reduces on the assignment
  side to Φ(B).
* For p A (λx:D.b) a the proof of the
  operator contains, below any assignment
  reductions, the second-line application.
  Thus its L reduces through B to Πx:H.K.
  Choose λx:Φ(D).b′ in the proof of f:L.
  By induction it gets Φ(L), hence also
  Πx:Φ(H).Φ(K). Lambda inversion now gives
  b′:Φ(K) under x:Φ(D), reducing the
  codomain of the introduction if needed.
  The chosen a′ has type Φ(H) and by test 2
  also Φ(D). Apply **exact** R substitution
  and the same two reductions as in the
  structural case.
* For p A p a the second argument forces
  L = I. Test 1 and normality force the
  exposed product to be I too. This gives
  a′:e. Use the first-line proof with a′.

No assumption that a transformed assignment
is itself sorted has entered this induction.

### Which short paths are covered?

For any normal m and j ≤ 3, every result of
at most j contractions from m[ι/p] belongs
to Pⱼ(m), taking P₀ to give just the literal
substitution. Induct on m. Binders and
applications with no root step follow from
the component claims. If m = n a has a root
step at that application, inspect its **first**
such step. The operator n[ι/p] reached a
lambda using at most two earlier steps.

* If n = p, the result is λx:a′.x. All
  steps other than the root step are inside
  the argument or its retained annotation.
* If n = p A, producing the lambda takes
  one step. The root then returns the operand
  a. Discard the steps in A and use induction
  for all steps in a, before or after return.
* Otherwise n must itself have contracted
  at its root. It is an application since n
  is normal and cannot be a written lambda
  in this position. Its operator must have
  become a lambda in at most **one** step.
  The only cases are p or p A, the former
  already treated. Thus n = p A f, and both
  earlier steps have been spent returning
  f[ι/p]. Hence f is literally a lambda or
  p. The root step is exactly one of the two
  clauses numbered 3. There are no steps left.

This argument counts contractions under all
binders and inside erased fields. It makes
no assumption about a choice of redex.
The only initial step of g ι supplies ι.
Now apply (129) at M:e to obtain the bounds.

### A consequence for the hidden product

If step three loses sort e, **every** lookup
proof of M:e contains an application p A f
whose L does not reduce to B, even though
both reduce from A. In particular A is not
normal. No such subject can occur in M.
Tracing that proof node from the conclusion,
ordinary application, product and body
premises only select subexpressions.
The extra product premise of a lambda can
add a new codomain. Its domain was already
written. Thus a path must enter a stored
codomain. This locates the mismatch even
when the visible use of p is an operand of
a function with constant return.

Likewise if a proof passes test 1 and step
four fails, that proof must fail test 2.
At the failing node D ↠ H follows from
lambda inversion and test 1. Since H does
not reduce to D, D cannot be normal. Again
the node is hidden. These are necessary
conditions. An arbitrary unsuccessful
comparison alone does not prove loss.

## 130. The missing four-step case

**Theorem.** Each first loss in the table in
[§129](#129-repeated-uses-and-a-necessary-mismatch-in-a-product-proof)
is attained with one occurrence of p. For
three and five use [§127](#127-the-three-steps-and-the-two-endings)
and [§128](#128-why-two-steps-cannot-suffice).
Here is the middle case.

Use W, U, y and the closed X,Y,a of §§125–127.
Write id(V) for λz:V.z and put

    t₄(p) = p (U → U) id(U) y
    g₄    = λp:I.W(t₄(p)) .

This term is normal and uses p once. With
U,y fresh, t₄(p) has R type U. The second
typing needed in §127 is now

    p (X → X) id(X) a : X .

Take the first application at
(X → X) → (X → X). Supply id(X) exactly.
Only then reduce the domain of X → X to
Y to accept a. Thus test 1 passes, even
here. Test 2 fails as Y cannot reduce to X.

To check test 1 throughout the proof of
W, use the construction of §127. In the
formation of ρ, supply id(U) exactly.
The only other proof needed with p is the
specialized typing just displayed, inserted
in the sorting of E by exact substitution.
The other ingredients have proofs free of p,
with lookup for h. Inserting ρ, or inserting
the specialized value in place of a variable,
creates no extra application with **two**
arguments at head p. The former is a lambda
and the latter already has three arguments.
In substitution one copies proofs and
substitutes in their subjects. No subject
reduction is needed. Likewise, reducing
an assignment to expose a product adds no
proof of that assignment as a subject.
This gives a proof passing test 1, including
the product sorting for m(h).

The four steps are forced. They supply ι,
consume U → U, return id(U) and apply it
to y. The last two terms are literally the
last two of §127. Thus step four is the
first loss, with ordinary sort e at W(y)
and neither historical ending possible.

For **upper** membership repeat §126 with
a lower p in any permitted context. The
extra arguments U → U and id(U) are upper
by their Q proofs under the fresh variable
U. Thus t₄(p) handles U. If it reduced
to y, substitute G,q for U,y. Then

    p (G → G) id(G) q ι ↠ q ι ↠ M* .

The four inputs are upper by §119, but M*
has no R response. Thus t₄(p) cannot reduce
to y. On every request the fresh-input
lemma gives the exact specialized typing
of a further reduct, as in §127. This
proves upper membership and the same edge.

For comparison, the **three** step example
uses the specialized call p X a with L = Y
and B = X inside the sorting of E. Both
types are closed and sorted. Even strict
reduction from B to L does not give the
direction required by test 1. The four-step
example moves exactly this comparison to
test 2.

### Adversarial checks

Run `python3.12 -B experiments/overnight-identity-r2/retention.py`.
The [script](../experiments/overnight-identity-r2/retention.py)
uses de Bruijn indices. It compares all
endpoints through three steps **after**
literal substitution on twelve small Q
examples against the partial maps. There
are 12, 26, 50, 80 endpoints by layer,
counting once per example and syntax.
It checks positive R typings and reductions
from partial to full images. Five of eighteen
additional substitution comparisons need
strict reduction. The first draft of the
examples wrongly used an inhabitant of the
neutral type p e e at e, or the converse.
The corrected checks bind a variable at
the exact input or use e as the domain.

Two boundaries are worth retaining.

* In p I p e the returned p becomes ι. The
  last line of the map is necessary to cover
  its next contraction.
* In p (e → e) (p e) e, three steps after
  substitution can leave id(e) e. Its
  contractum e is outside the third partial
  map. It is still well typed. Coverage of
  the fourth step would need a new argument.

The script also checks the positive stages,
one use, redex counts and common endpoint of
g and g₄. It compares the two full images
on the actual terms. These are finite
checks, not a search for negative typings.
The universal bounds, proof tests and the
four-step upper argument are ordinary proofs
for review. No additional Lean check is
claimed. The original historical question
already has the earlier paired obstruction.
These results refine its location at the
fixed identity. They give no minimum over
arbitrary ordinary judgments.

## 131. One bare operand in a fully normal subject

**16 December 2026. The hidden product in §7.**
A single contraction in the only declaration
can destroy every R typing of a **normal**
subject. The affected variable occurs once
as the entire argument of a function with
constant return. The visible call keeps
**exactly the same type**. The missing
typing is forced in a product proof. There
can be just two lookups of the changed
variable in the entire old proof, counting
that product proof. [§132](#132-how-many-lookups-are-needed)
proves the minimum.

Use ★. As in [§123](#123-one-contraction-to-a-closed-normal-counterexample)
the positive proofs also work in any table
containing e:e and (e,e,e), and the negative
conclusions transfer by forgetting sorts.
Here is the precise result. Write v:A for
the whole old context and v:C for the new.

    A → C                         A and C have R sort e
    v:A ⊢R M(v):e                 v:C ⊢D M(v):e
    v:C ⊬R M(v):T                 for every T
    ⊢R Πv:A.M(v) : e              ⊢D Πv:C.M(v) : e
    ⊬R Πv:C.M(v) : T              for every T .

The old closed product has one redex. Its
contractum is normal. The same normal M(v)
appears on both sides. Thus the negatives
also exclude an R premise for a last
expansion in historical EP. Compare the
two redexes **in the open subject** in
[§124](#124-two-redexes-in-the-hidden-product).
Here the only redex in the source is in A.

### Construction

Take C, H, A, α and the six binders L with
variables z from §123. Thus C = ΠL.N(z),
and A changes just the final field by
applying a lambda to the newest variable
at its written domain. Set

    T = ΠL.e                    u = λL.N(z)
    D(f) = ΠL.f z               K(f) = ΠL.(e → f z) → e
    Z = Πf:T.D(f) → e           P = C → Z → e
    E(f,y) = Πd:C.Πl:H.Πk:K(f).k α (λt:e.y α)
    D₁(b) = e → b               D₂(b) = (e → b) → e
    Fⱼ = λf:T.λy:D(f).Dⱼ(E(f,y))
    w  = λr:C.λk:Z.k u r

    J(v) = Πs:P.Πk:Z.s v k
    M(v) = Πh:J(v). h w F₂ (λq:e.h w F₁ e) .

Use the same α twice at d,l. In particular
α does not use v, y or k. All abbreviations
are expanded without adding any applications.
Use the individual normal fields of §123.
The only occurrence of v in M(v) is **s v**
in J. In either context that call has R type
Z → e. Indeed P accepts C and the old v
can be given C by reducing A. The subsequent
application to k also has the same sort e.
No earlier declaration carries a copy of v.

The types Z and P have sort e, F₁,F₂ have
type Z and w has type P. These are closed
R judgments. For example in w the domain
D(u) for r reduces to C. Introduce h at
the literal J(v). For each j we have

    h w Fⱼ : w v Fⱼ
    w v Fⱼ →* Fⱼ u v →* Dⱼ(E(u,v)) .

Both segments take two head contractions.
Here the assignment, rather than the written
call, contains the redexes. Thus h w F₁ e
can be given E(u,v). **Every** R assignment
of h w F₁ e reduces from E(u,v). To see
this, project the first two applications
from the lookup of h. This gives an assignment
reducing from w v F₁. A product must be
exposed to consume e. By [head factorization](../formal/FrontierResearch/TwinStream.lean#L42-L49)
any such product reduces from e → E(u,v).
Substitute e in its codomain. This argument
also applies under the unused q.

### The two contexts

With v:A, E(u,v) has R sort e. In its final
lambda the call v α has the delayed return
of §123. That return has an R sorting. Its
contraction meets the domain needed by
k α, since u α reduces to N[α/z]. The
finite certificate checks this sorting.
One can instead reduce the **assignment**
E(u,v) to its normal form B(v) before
introducing q. Indeed

    B(v) = Πd:C.Πl:H.b(v)

for b of §123 with the outer variables in
the indicated order. The old sorting of
b works here too. The declarations of d,l
and v are closed. One may transport by
their permutation. Supply the introduced
lambda to h w F₂ using the matching choice
of reductions. This proves M(v):e in R.

With v:C, **no reduct of E(u,v) has an R
type**, including under h and q. Invert
the three products and the application
headed by k. The only varying field is
K(u). The normal lambda in the operand
would need a sorting of some assignment
of v α. Projection from C forces a reduct
of N[α/z]. The marked head and the fourth
and sixth arguments from l and d give
the [§117 exclusion](#117-one-finite-obstruction-and-a-local-lean-test).
This works under all the additional
binders. In particular it does not infer
failure for E(u,v) from failure for B(v).

Inverting the lambda at q now forces just
such a sorting by the bound on h w F₁ e.
Consequently M(v) and the new closed product
have no R type. Ordinary narrowing and
ordinary subject reduction give the two D
judgments, respectively. This explains the
failure of a proof that stops at the exact
return of s v. Instantiating h exposes a
later use of v in the **sorting of the type**
of a different lambda. There it is the
operator, with six inputs.

### Exact check

The named question was whether the sole
declaration change can force this loss
despite normality of M and exact retention
at s v. The combined Lean 4.33.1 stdin
test [bare](#122-regenerating-the-checked-inputs)
answered yes in ★. The conclusion
`bare131` checks the displayed open and
closed judgments, failure of both Finals,
the six-binder last-field change, normality
of the new closed subject, both literal
operand typings, the new store formation
and the closed typing of its parameters.
The negative proof treats every product
exposure. The positive proof uses E(u,v).

The 997,015-byte input has SHA-256
`ba7d02105d19fa1348e98af948ac85b7917e4bedf38aefa7cd5ae0ee79b18d4b`.
It used 43,767 instructions for positive
data. Lean exited zero. The axiom reports
for `bare`, `ok131` and `bare131` contained
only `propext` and `Quot.sound`. The
last-field proof `last131` used no axioms.
The 79 project sources in the import closure
matched the existing cache checkout of §117.
This was one local test using existing
imports. The exact use counts, the variant
with reduced codomain and the transfer to
larger tables are separate arguments.
No independent replay of this test or
library integration is claimed.

## 132. How many lookups are needed?

Here is a general lower bound for the
[§7 question](#7-a-smaller-place-to-check-in-the-original-r-proof).
It explains why reducing the number of
**written** occurrences to one cannot solve
the hidden-product case.

Use any specification. Let Γ and Γ′ be
R-valid and differ only in the declaration
of v, with convertible old and new types.
Later declarations need not omit v. Use
the lookup presentation of §129, with no
implicit copies of context validity proofs.
Count in the proof **tree**, expanding any
sharing. Let n(t) count the free occurrences
of v in the syntax of t, including all
annotations. Freshen binders away from v.

**Accounting identity.** In a proof π of
Γ ⊢R m:T let L(π) count leaves looking up
v. For each lambda inference i write Bᵢ for
the actual codomain in its required product
premise. Include lambda inferences inside
such premises recursively. Then

    L(π) = n(m) + ∑ᵢ n(Bᵢ) .

Induct on the proof. At lookup and axioms
the formula is immediate. Applications and
products add the two counts. Reducing an
assignment adds nothing. At λx:D.b the two
premise subjects are b and Πx:D.Bᵢ. They
contribute n(b) + n(D) + n(Bᵢ), besides
their own sums. The first two terms are
precisely n(λx:D.b).

**Transfer test.** Call an occurrence bare
here if it is the **whole operand** in a
subexpression f v. Suppose every occurrence
in m is bare, and every occurrence in each
Bᵢ is bare within that Bᵢ. Then

    Γ′ ⊢R m:T .

Induct on the proof with arbitrary valid
suffixes. An unchanged lookup keeps its
type. A subject consisting of v alone
does not meet the hypothesis. At a product
recover the domain sort first and extend
at the same domain. At an introduction
the stated condition applies to the whole
product premise, and to the body separately.
Recover that product at its original sort
and then the body at its original assignment.
The axiom and assignment reductions stay
unchanged.

At f a, if a is not v, both children meet
the condition. If a is v, recover f at the
old Πx:D.B. By inversion D reduces from the
old declaration. Join D with the new one
at U by confluence. Use v:U, reduce just
the domain on f to U, and keep B[v/x]
unchanged. This avoids a recursive demand
for v:D. No independence hypothesis on B
is necessary. This is the exact-return
step of [§8](#8-can-the-assignment-escape-from-the-argument).

**Sharp consequence.** If every occurrence
in m is bare and Γ′ cannot type m at the old
assignment, then in *every* old proof some
Bᵢ has a non-bare occurrence. In particular
L(π) ≥ n(m)+1. In §131, n(M) = 1. The
single added occurrence is in the codomain
for λq:e.h w F₁ e, where v heads v α.
The next stored return for the lambda in
that sorting omits v. It is the delayed
return of §123 on α. All other stored
codomains omit v. Thus L = 2, attaining
the lower bound. If the hidden codomain
is taken to be B(v), even that codomain
is normal. The proof still needs the
extra lookup.

The [finite check](../experiments/overnight-identity-r2/bare.py)
reconstructs these two chosen positive
proofs. It counts tree occurrences even
when subtrees are shared. It checks 1
written occurrence, 2 lookup leaves and
1 stored codomain mentioning v in each
case. It also checks the unchanged call,
the four head contractions and the two
marked arguments. During development a
raw codomain still under the unused arrow
binder was used at the outer depth. The
script now instantiates that binder and
checks the inverse lift before comparing
the types. The universal counting and
transfer statements are ordinary proofs.
The bound does not count variables in
unfolded proofs of context validity, and
does not apply to a non-bare visible use.

## 133. A hidden use at any prescribed depth

**Theorem.** Fix the one declaration change
v:A to v:C of [§131](#131-one-bare-operand-in-a-fully-normal-subject).
For every n ≥ 1 there is a normal Mₙ(v) of
size linear in n with just one written v,
the entire operand in s v. That application
has the same exact constant return in both
contexts. All the open and closed conclusions
of §131 hold for Mₙ. In particular the closed
source has just one redex, in A.

In **every** old lookup proof of Mₙ(v):e
there are exactly n+1 lookups of v. There is
one at each depth 0 through n. Here depth
counts crossings from a lambda inference
into its stored codomain sorting, including
crossings at normal codomains. At depths
below n each occurrence is again a whole
operand at a function with independent
return. At depth n it heads a call on six
arguments. There is a proof in which all n
intermediate stored codomains carrying v are
normal. Thus no fixed inspection depth finds
the non-bare use in every failing example.

Compare [C020](../research/claims/C020.md),
which varies a declaration while fixing a
call, and [§91](#91-any-finite-number-of-consecutive-forced-openings),
which lengthens a context. Here the old and
new contexts, including the redex, are fixed.
The measure is different from the rank of
[§12](#12-counting-only-the-returns), which
charges only non-normal returns. Section 134
treats that rank at the identity.

### One copy suffices

Use D(f) and E₀(f,y) = E(f,y) of §131. The
same recursive step will also be used with
the alternative base of §125. Change the
parameter type of the last argument by
passing a function b:e → e. Define

    Z₊ = Πf:T.Πy:D(f).(e → e) → e
    δ₁ = λx:e.e → x             δ₂ = λx:e.(e → x) → e
    Fᵢ = λf:T.λy:D(f).λb:e → e. b (Eᵢ(f,y))
    P(f) = D(f) → Z₊ → e
    Jᵢ(f,y) = Πs:P(f). s y Fᵢ
    Vⱼ(f) = λr:D(f).λk:Z₊. k f r δⱼ
    Eᵢ₊₁(f,y) = Πh:Jᵢ(f,y). h V₂(f) (λq:e.h V₁(f) e) .

The f,y bound in Fᵢ are fresh. In particular
Fᵢ is closed. Eᵢ₊₁ contains only **one**
copy of Eᵢ. All terms are written in full,
with no application added to expand a name.
At generic f:T, y:D(f), the Eᵢ are normal
and have Q sort e. Moreover Fᵢ:Z₊ and
Vⱼ(f):P(f) have Q proofs. The base follows
from §131 by taking just the generic body
inside D₁, or from §125 for the other base.

For the induction, the first assigned type
of h Vⱼ(f) is Vⱼ(f) y Fᵢ. Its head path is

    Vⱼ(f) y Fᵢ →² Fᵢ f y δⱼ →³ δⱼ (Eᵢ(f,y))
                → Dⱼ(Eᵢ(f,y)) .                           (133)

These reductions of the **assigned type**
are allowed in Q. Use the induction hypothesis
to sort e → Eᵢ(f,y) for the inner lambda.
The two applications to e and to that lambda
now give the indicated Q proof. All operators
in the subjects of the application rules are
variables or applications.

### What remains after specialization

Put f = u and for the present y = v. Set
Mᵢ(v) to the normal form of Eᵢ(u,v).
At level zero only K(u) can change. At a
positive level there are three occurrences
of D(u), one in P(u) and one in each Vⱼ(u).
They can reduce independently. All other
fields are fixed, including Fᵢ. Thus every
reduct of Eᵢ₊₁(u,v) has this description,
retaining the written k u r δⱼ in each
selector. Normal forms exist here by the
six steps on u z. In this paragraph z is
the list of formal variables, **not** α.

Each intervening residual of D(u) or K(u)
has R sort e. Indeed u z supplies fresh
variables at their exact domains in order.
After any prefix of contractions the remaining
lambda typing follows by substituting those
variables into the original body and product
proofs. This also types the remaining
applications. The body of u is normal and
these substitutions only rename variables.
So the indicated prefixes exhaust reductions
in u z.

In v:A any residual input D′ of s accepts
v by meeting at C. In a selector with input
D″ one may supply r:D″ to k u by reducing
D(u) to D″. The assignment of that selector
meets the input of h by reducing D′ and D″
to C. Neither change affects (133). With
any of these annotations, **every** assignment
to h V₁ e reduces from Eᵢ(u,v). Project the
first application from the declaration of h.
The second must expose a product, so use
head factorization along (133). The variable
q is unused. The same projection works in
the new context and under additional binders.

Consequently inverting the inner lambda
forces a sorting of some reduct of Eᵢ(u,v),
one level deeper. Conversely, any such
sorting at e permits that choice for the
lambda by reducing the assignments of both
calls, including the input of h V₂.
At level zero the same old sorting as in
§131 works for every residual K(u). In
particular, reducing the remaining field
on α reaches N[α/z]. In the new context
every residual fails by §131. Induction
now proves old sorting for **all** residuals
and new exclusion for **all** residuals,
including under the extensions here. At each
level we can choose Mᵢ(v) in the old proof.
Closing v and using ordinary subject reduction
gives exactly the two ordinary judgments
of §131.

### Why the count holds for every proof

We use a simple support fact. If a subject
only uses variables from a set closed under
the free variables of their lookups, then
every R assignment uses only that set,
and the proof has no other free-variable
lookups. Work with lookup proofs. Induct on
the proof including each fresh binder in
the allowed set. At a lambda first apply
induction to its body to bound the free
variables of the codomain, then to its
product. Application uses substitution,
and reduction creates no free variables.

In particular, closed operands cannot hide
extra lookups of v. At a positive level the
store uses v once in s v. Its other pieces
are closed. The calls in the body use only
h and closed operands, except for the inner
lambda. The proof of its body also uses only
h and closed operands. The domain e adds
nothing. Its **codomain** proof must visit the
next residual by (133). At level zero the
only use is v α. Its assignment reduces from
the last field of A on α. This field contains
no v. The fields of the surrounding product
and α use only closed terms or the fresh
variables d,l with closed declarations.
There is no further lookup of v, including
in the proof of the final codomain. This
proves the count and depth assertions.

### A tempting shortcut fails

If the product is already visible before
Fᵢ acts, one can stop too soon. For level
zero use Z of §131 and F = λf:T.λy:D(f).E₀(f,y).
Set J(v) = Πs:C → Z → e.s v F. Try the two
selectors λr:C.λk:Z.Dⱼ(k u r). The first
product now gives the inner body assignment
**F u v**. This has R sort e even in v:C,
by reducing D(u) to C before applying to v.
The whole term is R-typable there. In (133)
the final δⱼ must be reached before any
product is available. This is why the new
parameter b is passed to Fᵢ.

## 134. Three steps at the identity with unbounded proof rank

**Theorem.** For every n ≥ 0 there is a
normal closed gₙ:G with one use of p as in
[§127](#127-the-three-steps-and-the-two-endings).
It is upper and gives the exact edge at
(∅,ι,I). The unique maximal reduction of
gₙ ι takes three steps to a normal term with
ordinary sort e and no R assignment.
Neither historical ending is possible there.

The minimum [§12 rank](#12-counting-only-the-returns)
of an R proof of gₙ:G is **n+2**. The test 1
mismatch of [§129](#129-repeated-uses-and-a-necessary-mismatch-in-a-product-proof)
is unavoidable at depth n+1. There is a proof
with no earlier such mismatch. Thus even the
minimum computation length of §129 puts no
bound on how far down the stored returns
one must inspect to find it.

### Same recursion, different base

Fix e:e and (e,e,e). Use D(f), E₀(f,y),
X, Y, a, Z and q from [§125](#125-the-exact-loop-in-three-single-steps).
In particular D(f) = C → ΠL.f z, X = D(u),
Y = C → C, and a is the identity on C.
Build Eₙ by [§133](#133-a-hidden-use-at-any-prescribed-depth)
with this base. Its Z₊ is a new type.
Keep Z in the **outer** pair of selectors.
Specifically take W and g from §127, replacing
just E(f,z) in L₁,L₂ by Eₙ(f,z). Use the
original q in the lower-input test.

The generic Q proof in §133 gives the
required new Q proofs for L₁,L₂. At an
exact t*:X the sorting of Eₙ(u,t*) follows
by ordinary **exact R substitution** in
the generic proof. Thus the positive part
of §127 and its argument for all lower tests
apply verbatim. At the endpoint any missing
sorting is now a sorting of a reduct of
Eₙ(u,a). No such reduct has an R type.
For n = 0 this is §125. For the induction
use (133). Here a replaces y as an operand
of s. It is normal and cannot fire there.
The changed domain D(u) in the two selectors
still occurs only in annotations, off the
head path. Hence each step forces the next
sorting, ending in the same exclusion.
This gives the claimed ordinary and negative
judgments, as well as the edge. The single
written occurrence and the three contractions
are unchanged.

### The forced assignments in the old proof

Work under p:I before supplying ι. Inverting
the outer lambda at m(h) in §127 forces its
body assignment to reduce from Eₙ(u,p X a).
Indeed the two product exposures there work
also with ρ(p U y). Its continuation receives
p X a in place of a. By projection and head
factorization every choice of product gives
a reduct of that same expression.

Continue into the sorting of that assignment.
For i positive, any reduct at level i has
the form of §133, now with one more field
that can change. The operand of s is

    p Xᵢ a                   with X ↠ Xᵢ ↠ Y .

Here and below use fresh, weakened variables.
The head p is blocked. The right-hand
reduction holds by normality of Y and
confluence. The two selectors contain no p.
Thus (133) forces in the next lambda a return
reducing from Eᵢ₋₁(u,p Xᵢ a). Its copy of
the type argument can only reduce further.
This gives n+1 successive stored codomains
at levels n through zero. At level zero
the normal identity a is still only an
argument, and the terminal inner lambda
has body

    (p X₀ a v) α .

Here v is the fresh variable of type C in
§125. The only changes in this field are
reductions of X₀. The other varying field
at level zero is the annotation K(u).

**Why X₀ cannot have reached Y.** In the
proof of p X₀ a the input of p X₀ is forced
to Y, since the only R assignment of a is
Y. Write the operator premise as Y → B.
If B = Y, supplying v gives C up to
reduction. After the six arguments every
assignment reduces from N[α/z]. None has
an R sorting, by §117. The terminal lambda
would require one. Therefore B ≠ Y. Test 1
fails here, since Y is normal. In particular
X₀ ≠ Y. Every earlier Xᵢ must also have
retained a redex. All n+1 stored codomains
are therefore non-normal.

**One further charge.** For arbitrary B,
projection from X, first on v and then on
α, forces the terminal body assignment to
reduce from u α. This term reduces in six
head steps to N[α/z]. If the assignment
were normal, confluence would make it a
reduct of N[α/z], still with its required
sorting. That was just excluded. This is
one more non-normal codomain on the same
path. None of these introductions is a
weakened closed lambda. The earlier ones
use h and the terminal one uses p. This
proves the lower bound n+2 even with the
optional exemption in §12.

### A proof attaining the bound

Use the unreduced type argument X at every
level and take each forced assignment to
be the exact Eᵢ(u,p X a). At positive levels,
where the occurrence is in s (p X a), give
p X the assignment **Y → Y**. Reduce the
input of s from X to Y. Its constant
return is unchanged. This passes test 1,
and the *syntax* of the operand still has
X. Reducing X in that syntax instead would
destroy the deeper proof. At the terminal
level take Y → X, so p X a v gets ΠL.u z.
On α take exactly u α for the terminal
return. Its sorting at e uses u:T and the
same six domain matches as in the generic
Q proof. The product required for this
lambda and the application to k α now use
the identical return.

For clarity, the rest of this proof can be
taken at zero additional rank.

* Q proofs contribute no charges. All their
  introduction products are normal. Use
  these proofs for the generic closed terms,
  the operands α, the outer declaration and
  the fixed constituents of X and K(u).
  To sort u z and u α use the R application
  rule with u:T. This adds no introduction.
* At Vⱼ(u), the non-normal D(u) occurs in
  the domain. The two actual introduction
  codomains are Z₊ → e and e. The product
  sorting uses D(u):e obtained as above.
  At the store use the constant-return
  application and the closed Q proof of Fᵢ.
* The only remaining charged branches start
  at the n+1 indicated returns and the
  terminal u α. The outermost abstraction
  at p has codomain e.

This attains n+2 and puts the first failed
comparison at depth n+1. This proof uses
only the diagonal entries. The lower bound
did not restrict other choices in the table.

### Finite checks and limits

Run `python3.12 -B experiments/overnight-identity-r2/layers.py`.
The [checks](../experiments/overnight-identity-r2/layers.py)
use depths zero through five. For §133 the
chosen old proofs give 1 through 6 lookups,
both with the raw and the normalized stored
assignments. The checks include different
reductions in the three domains and the
successful shortcut control. For §134 the
chosen proofs give 2 through 7 lookups of p
and the script compares each of the n+1
stored occurrences with its expected term.
It checks the three steps and the assignments
on both choices X,Y at the terminal call.
The counts of lookups and of charged returns
in §134 happen to agree. They count different
things. The final charged return u α is
p-free.

Two checks needed corrections. The size
increment is constant starting with the
first positive depth in the normalized §133
family. Level zero specializes K instead
of three domains. At the terminal call the
spine has nine operands, so α is the **last**
six. Taking the suffix used for the shorter
identity spine of §125 included extra inputs.

The two families and the minimum-rank proof
are ordinary mathematical results for review.
The finite checks do not prove universal
claims or compute minimum ranks. The local
Lean tests of §§127 and 131 cover their
stated individual witnesses. They do not
cover this induction.

## Earlier exploration and controls

Sections 1–112 below are earlier stages of this investigation.
Statements there that no example was known describe those stages.
The proposed resolution and its verification status are above.

**Initial checkpoint.** I get the
equivalence in [the self-loop draft, tests 3 and 4](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/3b4c94e5e1af2a0fe902f4e08a1de3230091144b/notes/2026-12-15-identity-self-loop.md#third-test-requiring-just-the-empty-context).
I do not get a failing loop. Here is a finite sufficient test against one.
It works on nonnormalizing programs, including a closed example in the
fourth test. It also proves preservation of the *chosen* sort throughout
the delayed example of #139. The full note has no Lean certification or independent
review. The small stdin checks are identified separately.

**Follow-up.** [§8](#8-can-the-assignment-escape-from-the-argument)
answers the local question in §7. The function can keep the exact
return even for a dependent application. [§9](#9-one-use-and-two-ways-back)
shows where this fails to extend to the written term. One occurrence
as an independent argument still tests all of historical EP if a
declaration stores it or one later call has a return that forgets its
argument only after a single contraction. [§10](#10-which-discarded-uses-are-safe)
proves a sufficient erasure condition. [§11](#11-one-exact-contraction-inside-the-hidden-product)
tests a single exact step inside an identity annotation.

**Return bounds.** [§12](#12-counting-only-the-returns) gives two
lower bounds for the proof in §7. [§13](#13-a-hidden-product-with-a-closed-identity-as-its-old-return)
puts the closed identity and the hidden product on two paths from
one R-sorted declaration. [§14](#14-exact-costs-at-the-hidden-product-and-the-fixed-declaration)
gives matching counts **if** historical EP fails. These are ordinary
arguments with separate finite controls and a narrow Lean test.
[§15](#15-one-exact-identity-can-permanently-raise-the-minimum-rank)
shows that even the minimum cost on every later reduct can jump
arbitrarily far without any loss of typability. [§16](#16-one-exact-substitution-before-the-hidden-declaration)
reduces the remaining question to a single exact substitution of
the fixed identity with one later, weakly normalizing declaration.
[§17](#17-one-root-redex-and-two-fixed-identities) gives a single
root redex with a fixed domain family and a fixed argument. In the
self-loop only one argument varies, at a fixed normal type.
[§18](#18-a-hidden-product-with-at-most-five-contractions) isolates
Six at a fixed lambda-free target declaration. A failure would give
two possible first steps, both losing every future R typing.
[§19](#19-keeping-an-earlier-argument-fixed-through-later-declarations)
shows how to use exact arguments at nonnormal domains. It excludes
a class of mismatches at the shorter product in §18.
[§20](#20-checking-the-actual-uses-of-a-bound-identity) handles
bound identities by checking the original proof. If postponement
fails, a single comparison in a stored return can carry the loss.
[§21](#21-why-a-uniform-path-out-of-the-operator-is-too-much-to-ask)
shows why one uniform way of repairing that comparison would require
historical EP. [§22](#22-a-hidden-product-reached-with-only-lower-arguments)
gives two fixed subjects. The full question persists even when every
argument and every application prefix in their bodies is lower.
[§23](#23-when-the-declaration-can-always-recover) characterizes
recovery of the declaration and isolates the extra sorting needed
at the final product. [§24](#24-how-much-recovery-is-needed)
separates the normal case, the unrestricted case and the open
question for declarations that can always recover.
[§25](#25-one-variable-suffices-even-for-joint-recovery) reduces
the last question to one variable with a fixed normal declaration.
[§26](#26-pull-the-first-product-back-before-the-activation) shows
how to locate the exposed product before supplying the inputs.
Any loss here is already visible in the closed call on v.

**Prior work for §§27–30.** [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124)
already gave the [program delivering an exact value](2026-12-14-head-delivery.md),
[reflection through neutral images](2026-12-14-neutral-reflection.md)
and the [binder construction](2026-12-14-binder-capture.md).
The arguments below reuse those ideas. The ordinary proofs here
have a different scope from the earlier Lean results.

[§27](#27-exposing-the-exact-value-after-several-substitutions)
proves a conditional exclusion for the hidden product. Under Six,
normal pieces assembled by applications and compatible substitutions
can be delivered literally at the head. The pieces need not agree
on their types until earlier inputs have been supplied.

[§28](#28-replacing-a-nonnormal-declaration-by-a-normal-call)
extends the test to reductions outside binders and to contexts
in which normal variable applications can represent declarations.

[§29](#29-when-no-reduct-can-meet-the-condition-on-declarations)
shows the limit even on a declaration that always recovers.
[§30](#30-a-single-identity-step-with-all-redexes-under-one-binder)
keeps the full question when every redex function mentions
a fixed outer binder only in annotations.

[§31](#31-allowing-earlier-types-in-the-normal-replacement)
uses C075 to reflect typings when the replacement may return
an earlier type. It extends the positive declaration test.

[§32](#32-passing-a-bound-variable-to-several-normal-pieces)
gives a rule for binders. It reaches the loop of §29 and a
Hard predicate outside the earlier RawCall test.

[§33](#33-one-context-for-several-dependent-calls) gives a
simultaneous test for a finite dependent context with a
prescribed sort at each declaration.

**A test without assuming Six.** [§34](#34-erasing-one-variable-in-a-hidden-product)
reduces historical EP to erasing one variable. Two closed
normal functions at the fixed identity differ at one leaf.
Their first products have R sort e. The question is whether
they can share any R-typable reduct.

[§35](#35-a-marker-in-one-fixed-declaration) keeps the
marker in a single fixed annotation. It can never be
copied. The hidden product changes by one closed step
elsewhere. Both ways of erasing the marker matter.

[§36](#36-a-product-first-visible-after-supplying-earlier-arguments)
handles later products under Six. They can become
visible one by one as each argument arrives. This
gives a test at a first failed lambda in §7.

[§37](#37-keeping-the-instance-itself) gives a case
where the same choice works for all later arguments.
Under Six in ★ it gives the exact types of the
projection arguments and the unreduced output of §1.

[§38](#38-comparing-the-first-returns-of-hidden-products)
drops Six when the new product can give the old first
return. It allows dependent returns and arbitrary
terms. One step on the old return already tests EP.

[§39](#39-one-argument-is-safe-at-the-fixed-change) and
[§40](#40-the-second-argument-and-the-two-copies)
separate one from two arguments to h at the fixed
change J′ to J. The second already tests all of
historical EP. One hidden product has two sorted
choices for the same variable. Can we use one
choice in both places?

[§41](#41-two-disjoint-changes-can-be-undone-together)
excludes disjoint steps in ★. It proves the application
case for all specifications and tests the binder condition
on a four-sort table.

[§42](#42-one-nested-pair-of-steps-inside-a-closed-product)
reduces historical EP to a pair of nested steps in a
closed product. Both uses start with the same call.
The corresponding test at h now has no older input u.

[§43](#43-the-two-uses-need-never-appear-in-the-subject)
keeps one written occurrence throughout every reduction.
The other use arises only in an assignment needed for
lambda introduction.

[§44](#44-a-signed-graph-on-one-proof)
gives a second finite test at a hidden product. Each
application constrains two sets of possible arguments.
Either of two parity checks can suffice.

[§45](#45-comparing-only-the-changes-of-type)
separates uses of a product by the labels of its inputs.
It also proves a limit on the two graph tests. Used
alone, they imply weak normalization.

[§46](#46-two-labels-at-the-hidden-product)
tests the comparison on two normal projection inputs and
on a hidden product that uses a separate handling proof
for a nonnormalizing tower.

[§47](#47-supplying-a-list-of-neutral-arguments) gives a
direct repair when a function calls its parameter on
neutral inputs, even at dependent types. [§48](#48-the-next-call-of-the-same-selector)
changes just one use at a fixed selector. A second
argument already tests the entire handling question.

[§49](#49-three-steps-in-an-arbitrary-context) gives the whole
historical question at the last of three forced contractions.
The function is normal, with just one use of p:H. An open
normal argument carries every local variable exactly once.
Their declarations need not have normal forms.

[§50](#50-a-function-at-a-generic-type) allows function
inputs when the generic declaration cannot expose a product.
[§51](#51-giving-the-list-and-accepting-the-list) relates
a list to a single function that supplies it. For a fixed pair
of closed normal functions, one order of the inputs is safe.
Reversing two of them tests all of historical EP.

[§52](#52-keeping-the-assignments-of-the-projections-sorted)
constructs the normal representation used here without a
hypothesis on arbitrary closed instances. Two projections
retain the exact new assignment at every compatible supply
of the locals. No preservation across arbitrary reductions
of that instance follows.

[§53](#53-a-normal-test-of-an-arbitrary-assigned-type) uses
a closed normal declaration to recover the type of a return.
[§54](#54-applications-with-arbitrary-returns) turns the
product test into a rule for a finite list of handled
arguments. The intermediate types need no cofinal sorting.

[§55](#55-a-predicate-that-accepts-every-handled-list) shows
why even all nonempty lists in §54 leave a gap. A fixed
predicate passes them all. Its use as a single argument
in a one-variable context tests historical EP.

[§56](#56-exactly-which-inputs-need-a-sorted-assignment)
finds the exact sorting requests in a normal proof over
generic type and value pairs. They can arise at any depth
in the inferred codomains. [§57](#57-how-many-inputs-remove-the-obstruction)
uses the last marked input to classify the predicates
that test the whole question conditionally.

[§58](#58-getting-the-requested-reduct-itself) strengthens
the two comparison graphs. They can give R typing at each
reduct, including for both nonnormalizing hidden products
of §46. A rule discarding unused type proofs is important.

[§59](#59-allowing-arbitrary-r-proofs-in-the-forward-test)
removes the normality assumption in one direction of §56.
[§60](#60-a-universal-test-using-fresh-variable-heads)
extends the predicate test to arbitrary ordinary E. A single
normal function suffices to detect the relevant failures
if EP fails.

[§61](#61-which-indexed-identities-can-erase-the-hidden-loss)
tests whether a family must retain its index in a hidden
product. [§62](#62-a-fixed-closed-family-with-no-usable-product)
gives a closed identity which can take only neutral inputs.
The full obstruction still arises when it is used as an
argument. No counterexample is known.

[§63](#63-what-joint-recovery-implies-after-a-substitution)
and [§64](#64-finite-composition-with-a-joint-template)
show what a positive answer to §24 would give. Even nested
calls with nonnormal templates would admit a sorted
assignment on some reduct. The assumption is open.

[§65](#65-closing-variables-without-fresh-tags) reflects R
typing through closed substitutions, even with identical images.
[§66](#66-one-identity-change-strictly-inside-a-closed-neutral-input)
puts the first change inside a closed input that can never become
a lambda. [§67](#67-what-the-two-closed-identity-tests-decide)
shows exactly which joint recovery question the closed versions
of the two specific indexed identity tests decide.

[§68](#68-which-variables-must-a-surviving-identity-call-use)
gives two ways to remove an identity under binders without J.
[§69](#69-transport-through-the-stored-sortings) follows the
change through a hidden assignment. [§70](#70-the-two-inputs-after-arbitrary-requests)
gives a necessary condition on any failing normal g of #137
and an open test where just one use misses the new condition.

[§71](#71-two-ways-to-keep-the-exact-return) covers normal
indices even at product returns. [§72](#72-a-single-pair-of-local-variables)
isolates a single p X y. [§73](#73-why-that-failure-cannot-witness-the-upper-self-loop)
shows that the resulting tester fails on ι exactly when it
already fails on a lower argument. This rules it out as the
upper operator in the self-loop.

[§74](#74-an-exact-return-for-every-other-input) and
[§75](#75-retain-the-lambda-in-the-first-product) give an
upper operator using p once on two arguments. Only the
identity class can fail. [§76](#76-three-scopes-of-the-upper-test)
shows that the closed normal test is equivalent to Six,
even with the upper requirement. The closed test allowing
nonnormal inputs in this family is equivalent to J.

[§77](#77-one-more-argument-inside-the-assignment)
puts the upper test back at p X x. Just one application
in the assignment separates it from a test that a lower
argument can fail. [§78](#78-reading-both-tests-on-the-same-arguments)
gives an exact comparison on every handled argument
under each of the three failure hypotheses.

[§§79–81](#79-descent-through-hidden-products) exclude an infinite
chain of first returns through local hidden products. In ★ any trap
must repeatedly apply a supplied head to an argument from outside its
code. A multivalued table can also force a change before introduction.

[§82](#82-an-infinite-run-with-the-first-assignments) constructs an
infinite sequence even when each lambda uses its first assignment.
All requests have short exits. [§83](#83-can-the-last-argument-be-discarded-in-an-ordinary-typing)
tests which variables a trapped return might have to keep.

[§§84–86](#84-changing-an-ordinary-sort-at-first-products) refine the
second exception for every specification. Changing to the required
ordinary sort needs only first products and literals. A forced change
can still use a function supplied from outside the code.

[§§87–88](#87-keeping-the-choices-at-an-unchanged-head) narrow this
event further. With the original formation choices retained, even
a multivalued table requires repeated use of affected heads on
lambda body paths.

[§89](#89-a-bare-use-that-forces-a-product-to-open)
forces a call only in the assigned type, even though
the input was used bare. [§90](#90-exactly-what-recovery-of-that-entry-would-prove)
shows that a general recovery lemma for that one
step would settle historical EP.
[§91](#91-any-finite-number-of-consecutive-forced-openings)
forces arbitrarily many such steps on finite inputs.

[§92](#92-following-the-argument-through-the-hidden-product)
rules out continuing that explanation forever.
[§93](#93-which-copies-must-be-used-again) identifies
two necessary cycles in an infinite run.
[§94](#94-computing-two-finite-graphs) uses them to test
for an R answer. [§95](#95-tests-on-the-two-cycles)
includes a nonnormal input and a false alarm.

[§96](#96-removing-an-avoidable-cycle-before-the-next-request)
uses reductions to remove avoidable cycles.
[§97](#97-which-deletions-work-on-the-infinite-example)
checks both §82 and a version with a product as exit.

[§98](#98-which-lambda-can-survive-an-open-reduction)
tracks individual lambdas through open reductions.
[§99](#99-an-exit-that-keeps-a-lambda) gives a
successful test even when every reduct has a lambda.

**Forcing a hidden product.** [§100](#100-reading-the-exact-product-from-a-fresh-variable)
recovers an exact dependent codomain using one fresh variable.
[§101](#101-restoring-a-missing-product-rule-using-a-fresh-variable)
uses that test to restore typings from the one-sort system
on a non-functional table where plain restoration fails.
[§102](#102-when-does-the-marked-term-still-type)
covers every link of the hidden chain and gives a normal
counterexample to the marking condition.

**A single repeating example.** [§§103–104](#103-a-fixed-term-where-one-must-open-a-product-and-eventually-stop)
give a closed term with a required first opening, a second one
available at every index and a proof for each finite stopping
point. Every finite proof must skip that second opening somewhere.
Always exposing two products fails even on this R-sorted term.

[§105](#105-one-substitution-of-a-normal-function-defeats-local-normalization)
gives a normal subject losing Poll's partial NF typing after
one exact substitution in ★. The R judgment survives.
[§106](#106-direct-normal-typings-for-the-inputs) and
[§107](#107-no-divergent-reduction-hidden-in-the-chosen-assignments)
check normal typing and strong normalization on the path.
[§108](#108-a-normal-subject-with-a-compulsory-first-opening)
forces the first product to open even on a normal input.

[§109](#109-when-can-a-mark-disappear-from-a-hidden-product)
pulls an exact last field back before supplying a marked argument.
[§110](#110-pulling-the-exact-return-through-the-list-of-calls)
applies this to §82, allowing a hidden declaration.
[§111](#111-replay-under-a-change-of-declaration-after-enough-arguments)
gives a sufficient test for §7 using one observation per mark.
[§112](#112-which-later-arguments-can-be-left-unrestricted)
handles a marked argument followed by other inputs.

**Main result.** In any PTS and R-valid context, decorate one ordinary
typing as in [C017](../research/claims/C017.md). If the finite graph below
has no cycle through a charged edge, **every reduct of this subject itself**
has an R assignment below the original type. In particular a literal sort
is preserved. Ordinary computation can cycle without charge. A failed
identity test would force a charged cycle for **every** decoration of
**every** reduct at e. It would also force a single actual infinite sequence
of failed sort premises, a stronger requirement than a cycle in the finite
graph. The [sixth test](#6-where-the-substitution-proof-stops) explains why
one more tempting exemption would already give universal historical EP.

## 1. Question, assumptions and independent check

Use [D, R and the two targets](../research/problem.md). Write ↠ for
compatible beta reduction, ≡ for convertibility and arrows in types for
unused binders. A handling proof for m at A responds to **each** m ↠ n
with n ↠ z and A ↠ B such that z:B in R, in the same context. It transports
along conversion of either input by confluence and reduction of assignments.
For the loop take e:e and (s,e,e),(e,s,e) for all s, with

    H = ΠX:e. X → X       i = λX:e.λx:X.x       G = H → e .

Both typed operands g:G and i:H already give g i:e in R. A lost reduct n
below that call has n:e in D by soundness and ordinary subject reduction.
At n:e the first ending needs n:e in R. The historical final expansion
also needs n:B in R with e ↠ B, hence B=e, besides the R sorting of e.
Thus even the weaker loss of this one sort at n would suffice. A failed
search at g i, or a failed choice of rule for n, cannot show this.
[Adams's printed display](https://tlca.di.unito.it/opltlca/opltlcasu30.html)
goes the other way and has the separate [C001 answer](../research/claims/C001.md).

My first test was to attack the upper proof at a dependent cast. The
following reconstruction uses [C033](../research/claims/C033.md),
[C088](../research/claims/C088.md) and [C109](../research/claims/C109.md).
All claims concerning the draft are conditional on those earlier results
with their stated hypotheses.

* Use legal triples and the test F of C033, L = F(U), U = F(L), L ⊆ U.
  A lower head applied to upper arguments remains lower at an ordinarily
  sorted result. Rename, concatenate the upper lists and apply its test.
  An upper head on lower arguments remains upper by the reverse choice.
  Use handling alone for an unsorted final sort. A variable is lower in
  an R-valid context, by neutral application and joining the domains.
* Put v=(∅,i,H). For upper w=(∅,g,G) take M=L ∪ {w}. In the test of i
  against M, the first argument T must handle e. The one-argument result
  λz:T.z handles T→T by repairing the domain at e. The second argument b
  is returned unchanged. A lower b accepts the rest. If b is w, the
  context must literally be empty. There can be at most one more argument,
  of type convertible to H, excluding w as H and G are distinct normal
  products. Upper g accepts it. This proves v in F(M), hence in U.
  The lower type argument G:e and the list G,g,i now witness failure
  upon adding v exactly when g i fails to handle e in this test.
  Conversely any loop excludes EP by C033. Substituting i exactly gives
  no further preservation theorem.
* Call a proof N if it uses only common rules and all its syntax, including
  intermediate assignments, is normal. Under ordinary substitutions by
  lower images into R-valid contexts, an N subject handles its assignment
  after all permitted maps and is upper when the assignment is sorted.
  A neutral spine is lower when sorted. Indeed at application the function
  is neutral in the original N proof, hence lower after substitution,
  and takes the upper argument. For a product repair the domain first,
  introducing a fresh lower variable converted in D to the old instance,
  then repair the codomain there. For a lambda with no arguments do this
  for its domain, repair its body, then request the resulting assignment
  reduction from the codomain premise and reduce the body assignment
  again before introduction. With a lower first argument use it directly
  as the new image and continue the lower list on the body. Formation
  premises come from inversion of the N product proof. The two base
  cases use variable images and axioms. Weakening restricts the map.
* For Z ⊢ E:e in N and the fourth-test projections q, write

      Cⱼ = Π Z₍<ⱼ₎.Xⱼ          qⱼ = λz:Cⱼ.z q₁ … qⱼ₋₁
      K = ΠZ.e      B = λZ.E     D₀ = K → e     r = λz:K.z q
      g = λp:H.p D₀ r B         g i ↠ r B ↠ B q ↠ E(q).

  The finite data require N sortings Xⱼ:e in their prefixes and R
  assignments to the qⱼ convertible to their specialized declarations,
  themselves convertible to Cⱼ → Xⱼ(q₍<ⱼ₎). The earlier q suffice
  to prove each qⱼ upper. Its empty test uses its normal R proof and an
  assignment join. A lower input at Cⱼ applied to the earlier upper q
  is lower at Xⱼ(q₍<ⱼ₎), hence accepts the entire remaining lower list.
  Ordinary conversion to the requested sorted type is essential here.
  B is upper by the N argument, r by the same lower-head calculation.
  For the R proof of r join each next domain separately and keep the
  instantiated codomain. Thus g has a normal R introduction and its
  one-input test uses the three upper arguments. The empty Z case works
  with K=e. This proves the finite positive certificate.
* Conversely take the C109 loss n:e in an R-valid Γ with no R-typable
  future. Close as ΠΓ.n:e in D. Represent that sorting by the enriched
  ordinary induction of C088, retaining N formation proofs. Each cast
  from m′:X′ to Y′ in Z,Δ′ uses X=ΠΔ′.Π_:e.X′, Y=ΠΔ′.Π_:e.Y′,
  C=ΠZ.X and a new c:C→Y inserted **before** Δ′. Here X′(q) ≡ Y′(q).
  Test the **old** list on X:e. If X(q) has no R-typed reduct we have
  the stronger loss already. Otherwise the reply V is a product.
  R inversion sorts V at some t and (e,t,e) suffices to introduce
  λz:C.z q at C→V. The generic neutral
  c (λZ.λΔ′.λ_:e.m′) Δ′ e has type Y′ and specializes back to m′(q).
  At application cast both operands, making the argument neutral, so
  substitution into the normal codomain proof creates no redex.
  At introduction cast the body to the represented codomain. Lookup and
  formation keep their declarations and input sorts, using the same cast
  for a required literal output. A bare sort without an axiom cannot
  convert to a sorted expression by confluence and ordinary reduction.
  This checks the exceptional case of C088. If all casts succeed,
  E(q) ↠ ΠΓ.n. Any R typing of any reduct of the latter would, by product
  inversion and substitution of the old variables at their reduced
  declarations, give an R-typed reduct of n. This also covers empty Γ.

Thus a failure gives a **single finite positive certificate** with an
unbounded negative condition, even if an earlier cast interrupts the
construction. In Ω⁺ this tests universal EP by [C092](../research/claims/C092.md).
In ★ it tests only ★. No transfer from the printed refutation is used.

## 2. Charge only a return to a stored type

The attempt to remove the final qⱼ by exact substitution has a precise
limit. Even given handling of Πc:(Cⱼ→Y).E in the earlier instance,
one can join the domain with the actual assignment, request the joined
domain and then substitute exactly at a further domain. This gives
**one** R-typed reduct of the instance. Reductions contracting a new
application of the inserted lambda need not factor through this request.
In particular qⱼ z can become z q₍<ⱼ₎ and start a new call. I instead
track where the new calls could send an abstraction's formation premise.

Decorate a finite ordinary derivation as in C017. Write each lambda as
λx:A.(b | B), storing a separately decorated proof of B:q from its
chosen introduction. The decoration also retains the formation rule.
Application and product have their usual children. Conversions keep the
subject decoration. Use fresh occurrence numbers even for equal terms
and copies of an identical subproof. Number variable occurrences with
their lexical binder known. The finite analysis uses these numbers.

1. For each position n compute possible lambda roots L(n). Seed a lambda
   with itself. At application n=(f a), for each l in L(f), include
   L(body(l)) in L(n) and L(a) in L(v) for **each** occurrence v bound by l,
   including occurrences in stores. Iterate to closure by union. Product
   binders receive no arguments. Free variables are fixed.
2. Use directed edges from a constructor to its written children,
   including domains but excluding stores. Also use n → body(l) and
   v → a for all the inclusions above. All these edges cost zero.
3. From a lambda to its store add an edge of cost one. Omit this edge
   only with a separate proof as below. Test for a directed cycle of
   positive cost. Equivalently assign each position a natural rank
   at least its successors' ranks plus the respective costs. If there
   is no positive cycle take maximal walk cost, which is finite after
   collapsing strongly connected components.

**Proof of the main result.** Carry decorations through any finite
sequence of subject reductions. C017's decorated substitution and
subject reduction keep the original D assignment. Concretely, reduce
inside a domain by changing the ordinary context of the body and store.
At a contracting root convert the decorated argument to the actual
annotation in D by joining products and projecting their domains.
Substitute in the body and every surviving inner store. Drop the
contracted lambda's store. At an application, ordinary correctness
sorts the instantiated codomain so the old assignment can be restored.
No R preservation under these steps is assumed.

Label surviving nodes by origin. An occurrence used at slot n can have
a root reached by zero edges from n. If that root is a lambda l then
l belongs to L(n) by the inclusions. More precisely, start each slot
with its own root. At a contraction the function root l was available
at the function slot, giving the edge into its body and the edges from
its variables to this argument. Append the already traversed paths
inside the body or argument. Copies retain their labels. Binding is
capture-free, so every substituted occurrence refers to a copy of its
original binder, even under later binders. A lambda's surviving store
starts at its own store slot, with the same substitution convention.
This induction uses the **inclusion edges**, not the claim that an
ordinary child can become its parent's head. Ordinary child edges
merely bound ranks. Thus real children never increase rank, and a
non-exempt stored type starts strictly lower. The same holds after any
further reductions of that stored expression as a subject.

In the R-valid context of any such decorated judgment m:T, prove
m:U in R for some T ↠ U by induction on (rank, written subject size),
ignoring stored fields for size. Strip trailing conversions by joining
the inferred assignment with the target. Equivalently use ordinary
generation through conversion and weakening at each constructor.

* Axioms and lookups give the starting assignments. For a product,
  induction gives the exact sort of its domain, then the exact sort
  of its codomain in the resulting R-valid extension. Use the given rule.
* At application, obtain an assigned product below the ordinary one and
  an argument assignment below its domain. Join these domains and reduce
  the assignments, leaving the codomain alone. Its instance reduces
  from the ordinary return.
* At λx:A.(b | B) of rule (p,q,u), get A:p and b:V with B ↠ V.
  Lift **this very reduction** on B by decorated subject reduction
  in the R-valid extension. The rank at V is strictly lower, whatever
  its size, so V:q in R. This forms the required product and lambda.

For a nonliteral target a separate passing decoration of its ordinary
sorting, when supplied, gives the R premise of a historical final step.
The graph theorem alone states assigned-type recovery. For g i:e or
any reduct at e it gives the exact R judgment without that extra test.

**Actual necessity.** From any failed weak conclusion descend through real
premises as long as one fails. Context extension uses a domain proof
already recovered. At a first stuck lambda all the real premises succeed.
For *every* possible R assignment V to the body below B, no V ↠ V′
can have an R sort t compatible with any available domain sort p′
through any (p′,t,u′). Otherwise introduce at Πx:A.V′ and join the
assignment. Choose one V. Its ordinary q sorting follows from B:q.
This is a new failed judgment at a lower slot if ranks exist. Without
ranks repeat, following the **actual** reductions with labels, under
strictly more binders. Finite syntax forces a recurrent charged edge.
The converse is false. For example a call-to-body edge can link two
different copies with independently acquired arguments. A cycle alone
does not track those arguments along a common reduction.

## 3. Two exemptions and the substitution argument

**Identity.** For a literal body x of its own lambda, omit the charge
when every possible domain sort p for this introduction admits some
(p,p,u). Repair the annotation at its original sort p. Use lookup and
the product with that same annotation on both sides. Its codomain
converts to the stored one by ordinary variable generation. Join the
assignments. A reduction in the annotation cannot change the body.
Do not assume the diagonal rule in a general table.

**Lookup.** Assume the mixed rules at e. Consider a lambda

    λd:e. j a₁ … aₙ,       j : Πw₁:A₁.…Πwₙ:Aₙ.B

where j is bound by a surrounding **product**, and the displayed
declaration prefix is literal. The a's can mention d. There is no
normality requirement on the A's. The following finite test permits
omitting this lambda's charge.

Mark the w's inside B. In a product mark its new variable exactly
when the domain has a free marked variable. At each expression do one
of the following, in order.

* If it contains no free mark, accept it whole, including any lambdas.
* For a product check both fields with the indicated extension.
* For a spine headed by a variable bound by a product, check all its
  arguments. Include a bare such variable.
* Optionally, **if every aᵢ is itself a variable bound by a product**,
  accept λs:e.v with v such a variable or s. Reject otherwise.

The product binders used for this test include those in the displayed
prefix and in the lexical surroundings. A product is never a beta
redex. A surviving occurrence referring to its variable retains that
declaration up to reductions, weakening and substitutions for older
lambda variables. If we descend into a store under that product, the
declaration is in the context there too. The test persists. Older
images cannot contain the fresh w's or their descendants. A reduction
in an unmarked piece cannot introduce a free mark. Marked product and
spine constructors persist, since their heads cannot be replaced.
A domain may lose marks, in which case the test only gets easier.
These observations apply also under binders in retained copies.

Here is the required **substitution lemma**, with the two levels of
precision separated. In an R proof call some variables stable, with
declarations depending only on earlier stable variables. Map to an
R-valid context. Give stable variables exact R images at their
instantiated declarations, the others R images at convertible
assignments. Extend under a binder by a fresh variable, stable if
its domain mentions only stable variables.

1. For a subject using only stable variables, its assigned type uses
   only stable variables and exact R substitution works. First prove
   the free-variable assertion without substituting. Use induction
   on R, at introduction first on the body to see that the product
   premise is stable. Reduction of assignments cannot add variables.
   At application project the assigned product and substitute the
   argument. Now induct again for exact typing. At a lambda the
   product induction gives validity of the new extension, then use
   the body induction. At weakening restrict the map. All other steps
   are the usual exact substitution operations.
2. For a subject passing the recursive test with unstable variables
   marked, its instance has an R assignment below the instantiated
   original one. For the optional last clause require variable images
   for all unstable variables. Stable subtrees use 1. For a variable
   join the two assignments. At product formation both sort inputs
   are recovered exactly, including under the fresh declaration.
   At applications use the same domain join as in §2. A final type
   reduction uses confluence. In the only extra lambda case the body
   becomes a variable with an R-sorted declaration by context validity.
   Its type converts to the specialized old body type by variable
   generation and the map hypotheses. Use e:e and (e,t,e) at the
   declaration's actual sort t, then join. This last argument works
   even if the mapped variable has a different declaration sort.

To apply this, invert the R formation of j's declaration in the
current valid context. Recover B:q under the formal telescope. Map
its older variables by weakening, and wᵢ to the current aᵢ. Ordinary
generation of the variable spine gives the required argument types
up to conversion, by product injectivity. The smaller real argument
proofs in §2 give the compatible R assignments. To be precise, peel
the decorated applications, using the ordinary assignment at each
argument occurrence. The assigned product at the head is convertible
to the declared product, so each domain matches the written instance.
Part 2 gives B[a]:q **exactly**. Apply j by joining each domain alone,
so the return is B[a]. Form e → B[a] and introduce. Ordinary variable
spines have a unique type up to conversion even in a multivalued table,
by lookup and product projection, so one last join suffices.

In particular this argument allows a live, nonnormalizing expression
inside an unmarked field of a dependent return. It extends the bare
syntax argument used in [C097](../research/claims/C097.md) in this
specific substitution setting. Merely checking whether the parameter
name occurs inside a lambda would miss dependencies through intervening
declarations.

## 4. Examples and attempts to falsify the test

The [small checker](../experiments/overnight-identity-r2/check.py)
constructs one D decoration per input. Its conversion routine checks
positive joins by weak-head reduction and structural recursion, raising
on its limit. At application the inferred function type reduces to the
selected product. Ordinary regularity and subject reduction justify
conversion to it. The two fixture tables have self-axioms for both
sorts used as targets when reducing an inferred assignment to a sort.
The script reconstructs the edge constraints from the final root sets
and verifies ranks on **all** nodes, or displays a cycle of the finite
approximation. A cycle has status UNKNOWN.

**An exact mismatch.** In the one-sort fragment let Z start with
u:H→H. Use X₁=H, q₁=λz:H.z. Put

    R₀ = u i e e        Y = R₀ → R₀      C₂ = Πu:(H→H).e→e
    v : C₂ → Y          q₂ = λz:C₂.z q₁
    E = Πf:(Y→e). f (v (λu:(H→H).λd:e.d)) .

Here X₂=e→e and the inner u is fresh. All generic proofs are N.
The second projection has R type C₂→(e→e), convertible to its
specialized declaration but unable to take that unreduced assignment
in R. Indeed z q₁ has only e→e by inversion. The fourth-test g i
still reduces to Πf:((e→e)→e).f (λd:e.d). The graph on the entire
call has rank 2 with no exemptions, giving e even at intermediate
reducts.

**Divergence.** Use the [C018 construction](../research/claims/C018.md#a-loop-with-a-visible-identity)
at sort 0 with F=λT:0.frame(T). It gives
Tᵢ ↠ frame(Tᵢ₊₁). Each frame below has a persistent product path to
its input. No T₀ has a normal form, since by confluence such a finite
normal form would have these paths at every depth. In the following
list bind each displayed parameter and take 0 as e in the one-sort
tests.

* Identity uses Πk:((T→T)→0). k (λd:T.d), exactly C018. The raw graph
  cycles. Omitting just the identity store gives rank 2.
* Lookup uses Πy:(0→T).Πk:((0→T)→0). k (λd:0.y 0).
* Dependent uses Πv:T.ΠR:(T→0).Πj:(Πw:T.B(w)).
  Πk:((0→B(v))→0). k (λd:0.j v) with B(w)=T→R w.
  The domain T may carry the entire loop and is independent of w.
* Hidden changes R's declaration to (0→T)→0 and B(w) to
  T→R (λs:0.w). The basic lookup test still cycles. The extra
  variable clause gives rank 2. The argument v remains a variable.
* Covered uses V=(λb:0.0→b) T and L=0→T. Set
  B(w)=k (λs:0.w 0) and take the frame

      Πv:V.Πk:(L→0).Πj:(Πw:L.B(w)).Πl:((0→B(v))→0).l (λd:0.j v).

  Even the extended graph returns UNKNOWN. **Exposed** changes V to L
  by one contraction under the original operator. Now the lambda in
  B(v) has a visible lookup and the graph has rank 2. By confluence
  this gives handling of the covered seed. It does not transport exact
  R derivations backwards. This falsifies using a cycle as negative
  evidence.

**Delayed agreement.** Use [the other investigator's example, table
1563](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/b9d581ccdcafa9c57c91bd2be904813b1ac547b0/notes/route-a-copies.md#try-to-falsify-the-test)
with axioms 0:0, 0:1, 1:1 and rules 000,101,110. Under V:1 let
frame(T)=V→((λz:1.z) 0→T). The inner argument uses 0:1.
Two uses of domain sort 1 return the body sort to 0. On ΠV:1.T₀
the unpruned graph gives rank 2 and exact R sort 1 at **every**
reduct. Inverting formation forces R sort 0 in V:1 on every reduct
of T₀, since only 101 gives output 1. In particular the Uₙ in that
note are safe at 0 however late the alternate proof at 1 agrees.
No comparison of incomparable stages or bound on n is needed.
For target (λz:0.z) 0 the R sorting at 0 and contraction to 0 give
the historical last step as well.

## 5. A finite nonnormalizing input to the exact test

Here is a compressed specification of a closed normal g, including
a recipe for **all** its positive certificates. It uses just e:e and
(e,e,e), so embeds in Ω⁺ at its fresh e. It is a control that passes i.

Take the identity version T₀ of §4. Use the inferred ordinary proof
tree from `check(tower("identity"), package=True)`, reading 0 as e.
At every application also include the inferred formation of the
product obtained by weak-head reduction of the function assignment.
Use §1's cast, even for redundant changes, in this fixed recursion.

1. Represent lookups by the matching local variable and sorts by e.
   At each product and lambda represent the domain and cast it to e
   in the generic context. Represent the second field under that domain.
   At a product cast the second field to e too. At a lambda introduce
   at the generic body's own assignment.
2. At an application first represent the selected product formation,
   then the function and argument. Cast both to the represented product
   and its domain respectively. Apply. At the outermost end cast the
   represented T₀ to e once. Treat each traversal as fresh and append
   the next projection only after its premises. Use the resulting Z,E,q
   in the formula for g in §1.
3. The generic assignment has an N sorting at each stage. This follows
   from the declaration at a variable, from e:e at sorts and products,
   from the body invariant at a lambda, and from neutral substitution in
   the represented codomain at an application. Every cast target has
   its indicated N sorting. The one-sort rule permits all these pairs.
   Ordinary source and target assignments are convertible by the
   positive checks at the corresponding rule. This includes domains
   and product bodies whose inferred sorts reduce to e.

Why are the R premises for these casts noncircular? For **each** original
assigned type T in original locals Δ, and each domain in its prefix, the
checker separately verifies a D sorting at e and a passing graph on its
open syntax. Free variables are fixed. Induct on prefix length to obtain
R validity, then §2 gives T:e in R. Thus the closed product
ΠΔ.Π_:e.T has an R sorting. It is a reduct of the cast source X(q),
since represented declarations specialize to the old ones by reduction.
Use this very product as V in §1. In particular the proof does not need
handling of the growing list to justify its next entry.

The finite recipe uses 6,661 distinct enriched inference calls and 5,618
distinct open sorting obligations, with 70 distinct decorated expressions
after forgetting contexts. Their maximum rank is 1 using only the identity
exemption. Counting casts with multiplicity gives **18,101 projections**.
The count adds one for a lambda, two for a product, two for an application
in addition to its three subtrees, and one at the end. The script checks
this description without materializing the expanded telescope. The proof
that the recipe works is mathematical, not a kernel check of that tree.

Now g i ↠ E(q) ↠ T₀. Section 4 gives e at every reduct of T₀.
Join any reduct of g i with T₀ and use the typing at that join. Thus
**g i handles e and has no normal form**. This gives a concrete reason
not to stop a search when an exact identity supply starts an infinite
computation. It does not establish exact R sorting at every intermediate
of this larger g i.

### A counterexample to completeness of the first two exemptions

Keep the same construction but use this **applied** frame in ★.

    V = 0 → T       B(w) = T → ρ (λs:0.w 0)
    frame(T) = Πv:V.Πρ:(V→0).Πj:(Πw:V.B(w)).
               Πk:((0→B(v))→0). k (λd:0.j v)

**No D decoration of any convertible representative of this seed
can pass §§2–3.** Yet every reduct of the seed has R sort 0.
This strengthens the negative check on a particular graph above.

For the impossibility, follow the [C018 argument](../research/claims/C018.md#why-no-choice-works)
in the decorated syntax. From a representative convertible to Tᵢ,
join with frame(Tᵢ₊₁). Its products persist, as do the variable spines
and the displayed lambda with body j v. Its label must be charged.
An exempt identity would still have its bound variable as body. A
lookup exemption from §3 would still satisfy the test, but the
declaration of j contains the marked use w 0 inside a lambda.
That use survives *every* reduction. The stored result converts to
B(v) by ordinary variable and application generation. Reduce the
store to a join with B(v). Enter the domain of this product. It
converts to Tᵢ₊₁ under the extra binders. Thus the charged jump
can be repeated without end. No choice of convertible stored types
or preliminary computation removes it.

Here one further exemption works. The checker calls it `bridge`.
Only the given positions of v,ρ,j,k under four products are used.
Allow independent reductions of their fields. It suffices that v's
declaration is Πx:0.U, ρ's declaration is A→0, and j's is

    Πw:D. C → ρ (λs:0.w 0)       with w absent from C.

All these conditions persist at a surviving λd:0.j v. Invert the
current R-valid declarations. The first gives a sorted U[0/x] by
exact substitution since 0:0. Thus λs:0.v 0 has an R assignment
0→U[0/x]. It converts to A by the ordinary sorting of j's return
specialized to v and uniqueness up to conversion for the variable
spine v 0. Join to apply ρ at sort 0. The field C is R-sorted by
inverting j's declaration and dropping w by strengthening. This gives
the R sorting of the whole specialized return, even if D and the
declaration of v have reduced differently. Apply j to v by a domain
join and introduce the required lambda. This justifies removing its
charge. With this additional rule the graph has rank 2.

For this frame the same finite recipe yields a second closed normal
g with **18,175 projections**. Its 6,740 enriched judgments give
5,671 sorting checks, 89 codes of maximum rank 1. Thus g i handles
e even though *no* convertible representative admits the earlier
two-exemption certificate. The proof of the extra exemption uses
only 0:0 and 000 at the visible calls and the actual formation
premises. The one-sort proofs lift to Ω⁺ by inclusion. The persistent
charged walk uses ordinary variable generation, so extra sort choices
do not remove it.

## 6. Where the substitution proof stops

Now remove the requirement that v's own product is visible. The
marked variable is still **applied once** inside the lambda.
Even the following single case, with j's declaration a literal
product, is equivalent to universal EP.
Here o is the **old** distinguished sort in [Ω](../research/claims/C024.md),
different from the new e of Ω⁺. Use the second restricted input of
[C068](../research/claims/C068.md#the-two-restricted-tests) in Ω,

    Γ ⊢R W:o       W = (λx:A.Πu:o.t) a  ↠  o → J
    Γ ⊢R I:o       I → J = t[a/x]       u unused.

Set L=o→I. Extend Γ in order by

    v:W,       k:L→o,       j:Πw:L.B(w),       B(w)=k (λs:o.w o).

**Claim.** For all these data, existence of any R typing of
λd:o.j v is equivalent as a test to universal EP. Equivalently test
the single substitution B(v):o in R. All these contexts are R-valid.

Indeed under w:L the call w o has assignment I and the abstraction
has type L by weakening I's sorting. This proves B(w):o, hence the
declaration of j using o:o and (o,o,o). The assignments W and L
join at o→J. Apply j to v by reducing the domain alone. This gives
j v:B(v) already in R. In D, convert v to L, repeat the proof of B(w)
to obtain B(v):o, and form the wrapper lambda at o→B(v).
Consequently EP gives the requested R typing, even if the derivation
ends by a final expansion.

Conversely every R assignment of j v reduces from B(v), by variable
and application inversion. B(v) is normal. Any introduction typing of
the wrapper therefore sorts B(v). Inverting its application supplies
an R typing of λs:o.v o. Drop d,j,k by [R strengthening](../formal/FrontierResearch/Thin.lean#L116-L131)
to recover the exact C068 test. The application with head k can only
have sort o, so this also proves the asserted equivalence with B(v):o.
Conversely its R sorting permits the wrapper directly. These arguments
work on the old data inside Ω⁺ by [reflection](../formal/FrontierResearch/Guard.lean).
For ★ the same construction tests only the one-sort question.

Thus the obstruction is already present for **one applied marked
variable** at an otherwise literal lookup. Omitting the charge in full
generality here would require the very implication that C068 isolates.
Any failure input also forces a positive-cost cycle for every ordinary
decoration of I:o and W:o separately. A passing graph on I gives J:o
by its one step. A passing graph on W sorts o→J at o, hence J at o
by inversion in Ω and substitution of o for the unused binder. Either
one forms λs:o.v o. More strongly, a passing decoration on any
convertible representative at o would give a sorted reduct of J by
joining, then inverting and removing the dummy binder on the W side.

## 7. A smaller place to check in the original R proof

**Later answer.** [§8](#8-can-the-assignment-escape-from-the-argument)
preserves the exact return of the visible
call. [§131](#131-one-bare-operand-in-a-fully-normal-subject)
gives a normal counterexample to stopping
there. [§133](#133-a-hidden-use-at-any-prescribed-depth)
forces a hidden operator use at any chosen
depth under the same declaration change.
[§134](#134-three-steps-at-the-identity-with-unbounded-proof-rank)
keeps the identity computation at three
steps while the necessary proof rank grows.

An attempt to blame the recurrent lambda on the supplied argument
does not suffice. [C106](../research/claims/C106.md) even permits
a normal unary identity at a lambda-free type in a different fixed
test in Ω⁺. Its own identity store need never be charged. More
usefully, its simultaneous **open** failure permits the following
test without any flow from an inserted lambda.

**Local criterion.** Change a declaration in an R-valid context to
a convertible declaration, keeping the remaining syntax, with the
new context R-valid too. Mark the changed variable and each later
variable whose declaration mentions a mark, including under proof
binders. Take an R derivation m:T in the original context. At each
introduction λx:A.b with any free marked variable in b (including
x if marked), look at its introduction codomain B:q. Check a §2
decoration of **B:q alone** in its original open context with all
free variables fixed, including x. It is enough to have some such
decoration, with the §3 exemptions if applicable, for each of these
sites. Then m has an R assignment below T in the new context.

Induct on the R proof, or on its height using inversion of the
introduction's product proof. At a changed variable use a common
reduct of declarations. Weakening restricts the change. Application
joins domains and product formation recovers both sorts exactly.
For a lambda recover the domain sort first, extending at the same
written annotation. If the body contains no mark, its original
assignment B and the B sorting transport exactly by §3 part 1.
Otherwise the body gives V below B. Transfer the selected ordinary
decoration of B:q to the changed extension. At variables this uses
ordinary conversion at the original declaration, available by
ordinary context conversion. No subject or stored field changes.
Apply §2 just to B ↠ V and form the product. Final assignment
reductions compose using joins. The rank of the *whole program*
is immaterial. In particular an open store can pass even if filling
its variables would create cycles.

Apply C106 with its J,J′, h:J→J′ changing to h:J→J. If the fixed
polymorphic loop exists in Ω⁺, there is a b:e in R under the former
declaration with no R-sorted reduct under the latter. **Every original R proof** of b:e
then has a marked-body site whose open B:q fails the criterion for
every decoration. In fact descend to a first failed inference as in
§2, now comparing the two contexts. The old B:q has its original R
proof. In the changed extension the body has an R assignment V below
B, yet no reduct of V can have any sort compatible with the domain
through any rule. Consequently even a passing D decoration at q on a
convertible representative in the original context is impossible.
Transfer that decoration, join with V and apply §2 at q to contradict
the exclusion. This pins the recurrent obstruction to a particular
open sorting in a finite proof. It is not a proof that the offending
lambda is a subterm of the written b, since it may occur in a proof
of formation.

**Next falsifiable step.** At this first marked site test the case
where the body uses h only through an argument whose *return type*
does not mention the formal argument. Can an assignment change still
pass out of that application into the required codomain? Follow
function positions and type reductions also in the stored sorting
proofs. An earlier changed lookup on the function side would defeat
a test based only on the written argument. The first pass stopped here.

## 8. Can the assignment escape from the argument?

15 December 2026 · [follow-up claim](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7728902533) · [previous version](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/1432a7a0f0f4dee281800d14af2d2650ce90c08b/notes/overnight-identity-r2.md)

**Locally, no.** Even a dependent return works. The two ways back
into a later sorting premise are different. The declaration of a
variable can store the written argument. A dependent return can also
copy it. [§9](#9-one-use-and-two-ways-back) shows that *each alone*
retains the full problem, even if there is only one written use of
the changed variable. These are conditional obstructions, not examples
of a failed EP judgment.

Take any specification, a proof Γ ⊢R m:T and a simultaneous substitution
σ into an R-valid Δ. Give each variable an R image at an assignment
convertible to its specialized declaration. Mark those for which we
are not supplying the exact assignment. Extend under a binder with
a fresh **unmarked** variable at the exact specialized annotation.
A weak answer is a proof Δ ⊢R mσ:V with Tσ ↠ V. An exact one takes
V=Tσ. These are answers on the unchanged instance mσ.

Suppose the original application uses f:Πz:A.B and a:A. An **exact**
answer for f and a weak answer aσ:L give the exact answer

    fσ : Πz:L.Bσ       aσ : L
    fσ aσ : Bσ[aσ/z] = (B[a/z])σ .

Reduce only the domain, using Aσ ↠ L. No sorting of L is required.
Independence of z is irrelevant. With a weak answer for f, join the
two reduced domains. The unchanged argument expression still goes
into the reduced codomain. This gives a weak answer for the application.

### Which lambdas still need §7?

Starting at a body go into the function of an application and the
body of a lambda. Stop at a variable, product or sort. Do not perform
a beta step. Check **all** introduction inferences, including ones
in the inferred product premises. Suppose that whenever this path
from the body ends at a marked variable, the introduction can be
repaired once both its premises have weak answers. Here repair means
a weak answer at the introduction. Then the whole proof has a weak
answer, exact if its own path ends elsewhere.

Induct on the R proof. A variable has its supplied answer, using a
join at a marked one. Weakening restricts the map. Assignment reduction
composes with an exact answer and uses confluence with a weak one.
An axiom or product gives the exact sort, using the first sorting to
extend the context in the product case. Application was just proved.
At introduction the product proof gives the **exact specialized product
at the original sort**, because a literal sort has no proper reduct.
Invert it to extend the context. If the body path ends elsewhere, the
body has the exact specialized assignment and we have the original
introduction. Otherwise use the stated repair. No hypothesis is needed
at a lambda whose path stops at its own bound variable.

For §7 the one changed declaration h alone is marked. Later declarations
still have their exact lookup assignments, even if they mention h.
Thus one need only check §7's open decorations at introductions on the
paths **from h**. Equivalently descend to a first failure, counting
product premises. Its body path must end at h. Otherwise the exact
body and the recovered product would type the lambda. In particular a
body using h solely in an argument cannot itself be that first failure.
It can have an earlier failure in the argument or in a formation proof.
The same conclusion for specialization does not require grafting the
§7 open decorations onto arbitrary images.

For the hidden W of §6, generation at its R application gives a:L
with A ↠ L. The literal product Πu:o.t has a literal sort, necessarily
o since the application has sort o. Product inversion in Ω and
strengthening give Γ,x:A ⊢R t:o. If no introduction in this last
proof has a body path to x, the lemma gives **t[a/x]:o in R**.
It suffices even to exclude immediate bodies x c₁ … cₙ, n ≥ 0,
throughout that proof. A path through another lambda would have an
innermost such lambda. This test inspects inferred types too.

[C055](../research/claims/C055.md) already checks exact heads on
a finite proof when the image types are reducts. Here compatible
images can first use joins. The path through nested introduction
bodies localizes the question of §7. The exact-function rule is the
Same case of
[C076](../research/claims/C076.md#the-finite-proof-test). The
localization also uses the path decomposition of the [actual applications draft,
tests 1 and 4](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/f96ad25393c8831648d65ecc7c7ed09f25e8312a/notes/2026-12-15-actual-applications.md#first-test-can-neighboring-choices-be-separated).
Here the subjects change by compatible substitution, and the exact
answer is literal substitution in the old assignment. There is no
restriction on the syntax of the images.

### A check using only the chosen inferences on the written term

For a single mark x, assume all other declarations and **all binder
domains** of m omit x. At each lambda require the body path above
to miss x and the actual introduction codomain B to omit x. Then the
same conclusion holds **without inspecting the inferred product
proofs**. Indeed A and B use only stable variables. Use §3 part 1 to
transport their product sorting exactly and induct on the written
body. For products use the written fields. The other cases are as
above. Check the actual B before any final reduction of the lambda
assignment.

Here is a sufficient way to check the absence condition on B.
For each application f a in the chosen inferences on m with x free
in a, require the codomain used for that application literally to
omit its formal argument. Retain the condition on the lambda paths.
By induction every subexpression whose path misses x then has an
x-free assigned type. At application its function has an x-free
product. No x enters on instantiation, by the condition or because
the argument is x-free. A reduction cannot introduce x. A lambda
uses the induction for its body and the x-free annotation. Products
and sorts have literal sort assignments. This proof also explains why
checking just the **nearest** argument occurrence loses information.

## 9. One use and two ways back

**Theorem.** In the restricted hidden-product test of §6, each of
the following restrictions on the new t **separately** still tests
universal historical EP. The earlier context does not mention x.
In either case x occurs just once in t, as a whole argument to a
function whose assigned return ignores its formal argument.

1. Every argument edge above x has this independence property.
   The occurrence is in one product domain. After the domain exposes
   a product, even the use of its variable has independent return.
2. All binder domains omit x. Just one more argument edge uses a
   dependent return. **That return contracts at its root in one
   step to a fixed normal expression omitting the formal argument.**
   Every other argument edge above x has literal independence.

Here an argument edge goes from a subexpression a to its parent f a,
and the returns are those of the selected R proof of the open t.
The conclusion is pointwise for each original §6 input. There is
also a closed version with C106's single fixed change, proved below.
The purpose of the one-step clause is to distinguish literal absence
from absence even after a very simple type reduction.

### Common data and the two instances

Use e:e and (e,e,e). For the following argument in a valid Δ take

    A:e, A₀:e, a:A₀ in R,    A ≡ A₀,    a normal,
    Δ,w:A ⊢R b(w):e,        Z = λz:A₀.z .

Use the following dichotomy for the particular input.

* Yes means b(a) reduces to V with an R sort s and a rule (e,s,u).
* No means **neither b(a) nor b(Z a)** has any R-typable reduct.

We need the dichotomy only for these two instances.

**From the hidden product.** In §6 take e=o, Δ=Γ,v:W,k₀:L→o,
A=L, A₀=W, a=v and b(w)=k₀ (λs:o.w o). This b(v) is normal.
By §6 the old test succeeds exactly when b(v):o in R.
For clarity, a typing of λs:o.v o gives an introduction product
o→V up to reduction, where J ↠ V by [C068](../research/claims/C068.md#which-product-is-relevant).
Reduce k₀'s domain and apply. Conversely invert and drop k₀.
If a reduct of b(Z v) has an R type, the inner operator in the
lambda is v or (λz:W′.z) v with W ↠ W′. In the second case **every**
assignment of this operator reduces from W′, by introduction and
application inversion. Give v that very assignment instead. The
application to o and the introduction still type, so the original
test succeeds too. This proves the dichotomy, without normality of W.

**From the closed identity.** In [C106](../research/claims/C106.md)
take Δ empty, A=D, A₀=J→J, a=i and any b with the indicated open
sorting. Work in Ω⁺ at its new e, or separately in ★. Every sort s
allows (e,s,e). Any R-typable reduct of b(i) has an R sort by
[ordinary reduction and someSort](../formal/FrontierResearch/ProductHead.lean#L51-L59).
For b(Z i) use the following special case of [marked identity deletion](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/f96ad25393c8831648d65ecc7c7ed09f25e8312a/notes/2026-12-15-actual-applications.md#fourth-test-follow-the-identity-through-the-entire-proof).

Mark any copies of the **closed** redex Z i. Write m ▹ n for deleting
the marked copies, retaining all other constructors. If m ↠ p then
p ▹ q for some n ↠ q. For a step above marks copy or discard them by
substitution. At a marked root contraction is the deletion itself,
and there is no internal step since A₀ and i are normal. Iterate.
Also if Γ ⊢R m:T, m ▹ n and Γ ▹ Γ′ with Γ′ valid, there is T ▹ U
with Γ′ ⊢R n:U. Induct on the proof. At the extra application rule
Z i has only assignment A₀ by inversion and normality, and i:A₀
by weakening. At ordinary application use substitution of related
arguments, at assignment reduction use the projection just proved.
Lookup, weakening, axioms and formation use the changed declarations
and the recovered literal sorts. At introduction first replay the
smaller product proof changing the annotation alone. Invert to extend
the context. Replay the body, then the same product proof changing
also the codomain according to that body answer. Thus an R-typable
reduct of b(Z i) gives one of b(i). This proves the dichotomy. In
particular the argument does not delete identities at arbitrary
convertible annotations.

### Making the old assignment reduce to a constant

The key step is to have an old sorting while the parameter is
visible, and a *constant* reduct even before supplying it. Write

    I = (λw:A.b(w)) a               K = λ_:e.a
    U(w) = (λz:(e→A). b(z (b(w)))) K .

Both I in Δ and U(w) under w:A have R sort e. For the latter,
z (b(w)):A gives **exact** substitution in the outer b. Apply the
lambda to K:e→A₀ by joining the domains. In particular

    U(w) → b(K (b(w))) ↠ b(a)

even with w free. The last path contracts each displayed copy of
the constant function. We use no subject reduction for R.

**Loss lemma.** On the No side neither U(a) nor U(Z a) has an
R-typable reduct. Fix c=a or Z a. While the outer lambda survives,
follow each occurrence of z (b(c)) in its body. These applications
are neutral. A beta step outside them can duplicate or discard them.
Inside, only the argument can reduce. Since b(c) has free variables
only in Δ, no surrounding substitution changes it. If even one copy
survives, inversion down to that subterm types a reduct of b(c).
Drop all extra declarations by [R strengthening](../formal/FrontierResearch/Thin.lean#L116-L131).
If all copies disappear, the body is a reduct of b(a), seen by
replacing the tracked calls with a throughout. Drop z as well.

On contracting the outer lambda the remaining marked calls become
K P, with b(c) ↠ P. K is closed relative to Δ and normal. Continue
the same argument. A contraction of K P yields a, which agrees with
the replacement. Other reductions are simulated on replacing marked
calls by a, since a marked application cannot supply a literal lambda
until it is contracted. Thus if no copy survives the **whole** result
reduces from b(a). If any survives, its argument is still required by
R generation. This proves the lemma for every finite reduction,
including steps under either binder and reductions in annotations.
Confluence alone would not show it.

### First restriction. One occurrence in a declaration

Extend Δ by fresh variables in order, using the following declarations
also for the second restriction.

    j : Πw:A.b(w)           k : (e→I)→e .

Both are R-valid. We already have j a:b(a) by a domain join.
For the first restriction put

    E(x) = (λw:A.e→U(w)) x
    N(x) = Πy:E(x). k (λd:e.y e) .

Under x:A we have E(x):e. Its assigned return e ignores w. Reduce
y's assignment to e→U(x). The call y e has return U(x), independent
of its argument. Introduce λd:e.y e using U(x):e. Reduce its
assignment and k's domain to e→b(a). This gives N(x):e in R.
Also E(a):e in R by the domain join, on **both** sides.

On Yes give y e assignment V by reducing U(a) and use the given
(e,s,u) to introduce the lambda. Reduce k's domain to e→V. Thus
N(a):e itself. On No any R typing of a reduct of N(a) must type
λd:e.y e. All assignments of y e reduce from U(a). Indeed the
first product of E(a) is e→U(a), and [head factorization](../formal/FrontierResearch/TwinStream.lean#L42-L49)
controls even a reduced declaration. The introduction would sort
a reduct of U(a), contradicting the loss lemma after strengthening.
The earlier failure is in a sorting proof. E(a):e survives.

### Second restriction. No occurrence in a declaration

Use an intermediate expression whose **one root step** forgets w.

    C(w) = (λz:U(w). k (λd:e.z)) (j a)   →   Q = k (λd:e.j a)
    I₁ = (λw:A.C(w)) a .

Here Q is normal. In the old context U(w):e, so λd:e.z can be
typed at e→U(w). Meet k at e→b(a) as before. Reduce U(w) in the
assigned domain of the outer lambda to b(a) and apply to j a.
This gives C(w):e, hence I₁:e by a domain join. On No, Q has no
R typing, since every assignment of j a reduces from b(a). Nor can
any reduct of C(Z a) have one. With the outer redex retained it
would sort a reduct of U(Z a). With it removed only Q remains.

Now extend by two more **literal products** and choose the written t.

    r : Πw:A.C(w)              f : (e→I₁)→e
    T(x) = f (λd:e.r (Z x)) .

Here Z x:A₀ in R by joining the input of Z with the assignment of x.
It has this **same exact assignment** after supplying a. In the old proof use a domain
join at r, keeping C(w) as return. Reduce C(Z x) to C(x) and sort
it at e before introducing the lambda. Reduce its assigned product
and f's domain to e→Q by the displayed contraction. Therefore
T(x):e in R. The single use of x is in Z x, followed on the way out
by the exceptional dependent argument of r and finally the independent
argument of f. The function side at every such edge is x-free.

On Yes, Q:e in R by assigning V to j a and using the available
product rule at the lambda. For T(a) reduce C(Z a) to Q *before*
introduction. Thus T(a):e in R. On No, a purported typing of any
reduct of T(a) must still type its lambda since f is a variable.
The body assignment reduces from C(Z a) by variable and application
inversion, allowing separate reductions in the declaration and
argument. The introduction sorts this reduct, which was excluded.
In this argument use the original r and f declarations if a closing
prefix has reduced. Each old variable can take the reduced declaration
by assignment reduction. Equivalently reopen that prefix by exact
substitution in order.

### What this says about the two endings

For t=N or T take

    W₁=(λx:A.Πu:e.t(x)) a       I₂=(λx:A.t(x)) a .

Both have R sort e, by reducing only the assigned domains to meet a.
They contract at their roots to e→t(a) and t(a) respectively.
For g:W₁ the call g e is already R-typed at t(a). Ordinary subject
reduction on I₂ sorts t(a) at e in D. Hence D types λd:e.g e at
e→t(a). On Yes both this exact judgment and the target sorting are
in R. On No any R typing of this lambda would sort a reduct of t(a),
by the same first-product argument and strengthening. So **both**
the direct and the final-expansion endings fail. This is pointwise
equivalence to the original §6 input in Ω. No failing input is known.

In the closed C106 instance one may close t(x) by prefixing products
over j,k and, for T, r,f. The declarations are x-free. The same
proof works by reopening them. Thus W₁,I₂ are closed and the only
supply is the fixed i. The closed-up t(x) also tests the fixed change
from x:D to x:J→J. On No any R-typed reduct there could be supplied
the **exact** i to contradict the loss at t(i). On Yes the proofs
above work with x:J→J itself in place of the supplied occurrence
of i, keeping a=i fixed in the definitions. In both cases the ordinary
sorting at e follows by conversion of x. The only reduct of e is e,
so an optional final expansion cannot conceal failure at this sort.

By [C106](../formal/FrontierResearch/FixedPredicateTests.lean#L35-L39) a failure of
universal EP would supply a No input in Ω⁺. The separate statement
in ★ tests only ★. These conditional implications concern historical
EP. They do not change the printed answer.

### Controls and the remaining question

The [finite replay](../experiments/overnight-identity-r2/arguments.py)
uses one-sort derivations in a table with multiple axiom and rule
outputs. It checks the two open shapes, the changed declaration,
supply, both precursor arms and the exact wrapper. The first example
uses W=(λu:e.e→u) e and I=(λu:e.u) e. The second uses C106's actual
D and i with a small positive b. In each the actual declared type
cannot reduce back to the old one. The checks force the indicated
choice at the critical introduction, reject a reverse assignment
step and compare the two available product outputs on a small
separate formation. They establish no negative typing claim.

For another control take h:e→((λu:e.u) e), changing to h:e→e.
The old return of h e is independent of its argument but unavailable
exactly after the change. By inversion the new return can only be e.
Thus the exact function premise in §8 matters. All these controls
succeed on the historical question.

**Where §9 stops.** An argument cannot change the exact return locally.
Following the written uses loses the formation proofs. In the
second construction even a normal, parameter-free target Q can
lack every R typing if the hidden test fails. The next question
is whether an actual failure can keep forcing a new such sorting
through the earlier declarations. A useful descent must compare the
open proof of the return **before** the actual argument is inserted
with the later proof demand, including the case where copies of the
argument occur only in discarded annotations.

## 10. Which discarded uses are safe?

**Positive result in every specification.** In §8's check on the
written term one can replace literal absence by absence after
[C074](../research/claims/C074.md#rules) reductions. This distinguishes
an ordinary discarded argument from a discarded annotation. It also
isolates a single change *inside* the hidden product on which this
method would have to improve.

Write P ⇝ Q for the **Chain** of C074. It is contained in ↠, is
reflexive and transitive, and is closed under the constructors and
substitution. From P ⇝ Q and P ↠ V obtain V ⇝ Y with Q ↠ Y.
Every R sort of P is an R sort of Q. See [projection and sorting](../formal/FrontierResearch/DelayedTreeChain.lean#L16-L51).
A path out of a product projects to paths on its two fields. In a
single round the only possible outer constructor in the [rules](../formal/FrontierResearch/DelayedTree.lean#L43-L65)
is structural product, with the lifted identity under the binder.
Iterate. In particular ⇝ permits contracting a call whose parameter
is unused, even in an annotation and even when its supplied operand
lacks the written type. Use the skip rule and retain every other
variable of the body.

Take a single mark x as in §8. Say a term can omit a variable if
it has a ⇝ reduct without that variable free. Impose the following
conditions on the chosen R proof, ignoring inferred product subtrees.

1. All context declarations other than x and all written binder
   domains can omit x.
2. Every lambda body path misses x, and **its introduction codomain
   can omit x**.

Then mσ has an R assignment below Tσ. If its path misses x, we
obtain the stronger answer mσ:Vσ with T ⇝ V. The second half of
condition 2 follows, for example, if at each application either the
written argument can omit x or the chosen codomain can omit the
formal argument.

### Proof

First recall how to carry an arbitrary R proof when every supplied
image has assignment Vσ for a declaration T with T ⇝ V. In this
paragraph there are no marks or omission conditions. The same
conclusion holds for every judgment. For lookup use the hypothesis,
and for weakening restrict it. At a product the two original sorts
are exact. Extend at the exact specialized annotation, lifting earlier
images. At application project the function path on the product,
join domains and retain the codomain. Its path survives insertion
of the **original written argument**, then apply σ. At assignment
reduction use projection against the old reduction, then specialize.
At introduction obtain the exact specialized product sorting by
induction. The body answer uses a ⇝ reduction of the old codomain.
Apply that reduction inside the specialized product by substitution
and congruence. Its R sort is preserved, so introduce. This is the
same proof pattern as [C076](../research/claims/C076.md#the-finite-proof-test)
with the substitution-closed relation of C074. In particular the
exact-function calculation of §8 is already its Same application
case.

Now let P:q in R in a local source context and P ⇝ P₀ with P₀
omitting x literally. Under condition 1 **P₀σ:q** in R. To see
this, replace each unmarked declaration by a chosen ⇝ reduct
omitting x and leave x's own declaration in place. The new source
context is R-valid. In declaration order, carry the original
sorting into the already changed prefix by the preceding paragraph
and apply preservation along ⇝. Carry P:q the same way and obtain
P₀:q. Now every variable except x is stable. Each unmarked image
can take its new declaration by assignment reduction, so §3 part 1
applies. This argument works also under local binders.

Induct on the written proof. Carry strong answers along paths missing
x as above, using just a weak argument answer at applications. On
other paths use §8's weak answer construction. A lambda uses the
preceding paragraph as follows. For its domain A:p first obtain
Aσ:p by induction on the written domain. Its body under that binder
has an answer at Vσ with B ⇝ V. Take B ⇝ B₀ omitting x. We have
B₀σ:q by the preceding paragraph in the extension. Project **B ⇝ V
against B ↠ B₀**, obtaining

    B₀ ⇝ Y        V ↠ Y        B ⇝ Y .

The first path preserves the required sorting. The second decreases
the body's assignment. Introduce using the original rule, which also
gives the strong answer on the product by the third path. Projecting
in the other direction would give only a raw reduction on the side
whose **sort** must be preserved.

For the optional application check, induct on the old proof to show
that every result on a path missing x can omit x. At a variable use
condition 1. At a lambda use that condition and induction on the
body. Product and sort subjects need no change. A trailing assignment
reduction preserves the property by projection. At application the
function has a product Πz:A.B with a ⇝ reduct omitting x, hence
B ⇝ B′ omitting x. If the operand a can omit x, combine the two
paths inside B[a/z]. Otherwise use B ⇝ B₀ omitting z. Project this
against B ↠ B′. This gives B′ ⇝ F with B₀ ↠ F. Thus F omits both
x and z, and the instantiated path ends at F. This proves the check.

**Targeted Lean test.** Does this order of projection suffice at
the lambda with an arbitrary substitution and prescribed sort?
Yes. A Lean 4.33.1 stdin check with the existing compiled
[DelayedTreeChain import](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/d5ffc42d26658f9278216e1efcda4b8c745dfef3/formal/FrontierResearch/DelayedTreeChain.lean)
accepted `jointReturn`. With B ⇝ V, B ⇝ B₀, b:Vσ in the extension
by L, and ΠL.B₀σ:s, it returned Y with the three paths displayed
above, ΠL.Yσ:s and λL.b:ΠL.Yσ, all typings in R. The check used
`cv.project cx.red` for cv : B ⇝ V, cx : B ⇝ B₀, then
`((Chain.refl L).pi (xy.sub σ)).sorting` on the product proof
and `vy.sub σ` at the body reduction. The axiom report was
`[propext, Quot.sound]`. This tested only the join at introduction,
using cached imports at the linked revision. It was not a build of
this branch or a verification of the rest of this argument.

### The annotation may already have a sorted constant reduct

Use either instance of §9. Define

    H(w,u) = (λz:(e→A). b(z (b(w)))) (λ_:e.u)
    L(w)   = Πu:A.H(w,u)          L₀ = Πu:A.b(u)
    C′(w)  = (λz:L(w). k (λd:e.z a)) j .

Under w:A,u:A the term H(w,u) has R sort e by **exact** application
at e→A. It reduces to b(u). Hence L(w):e, L₀:e and L(w) ↠ L₀.
The actual argument j is a variable of precisely that reduced type.
Nevertheless C′ can replace C everywhere in the second restriction
of §9. It contracts in one step to the same Q, with w occurring
only in the discarded L(w).

Indeed z a has assignment H(w,a)=U(w) by the domain join at A,
so the old introduction works. On No the contracted Q has no R
type. In a reduct retaining the call in C′(Z a), the annotation may
have reduced all the way to L₀. The body is normal. **Every**
assignment of z a still reduces from H(Z a,a)=U(Z a) by product
and application inversion. The inner introduction would sort a
reduct of U(Z a). This contradicts §9 even though the annotation
itself has the sorted constant reduct L₀. All later uses of C in
§9 depend only on its old sorting, the root contraction and this
loss. In contrast, in the one-step condition of that restriction a
call with unused parameter would meet the ⇝ test above.

## 11. One exact contraction inside the hidden product

This also answers the [question about variables retained only in
annotations](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/d487902d982ed8580037df509776a849b44699b9/notes/2026-12-15-recognizing-a-demand-for-a-sorted-assignment.md#limits-and-next-question)
as a conditional reduction. Use either input of §9, not the optional
declarations j,k,r,f. Put

    W  = (λu:A. e→b(u)) a          I = (λu:A.b(u)) a
    D(w)  = (λu:A. e→H(w,u)) a
    H⁺(w,u) = b((λ_:e.u) (b(w)))
    D⁺(w) = (λu:A. e→H⁺(w,u)) a .

Here H is from §10. Introduce fresh g:W, k:(e→I)→e. For w:A in R,

    D(w) → D⁺(w) ⇝ W

and all three terms have R sort e. The single step contracts the
call on λ_:e.u **at its exact domain** under the still open u:A.
For the middle sorting the new argument of b has exact type A.
The last path discards unused arguments, one per copied call. The
only application requiring a domain join in each construction of
D is the outer supply of a, apart from calls inside the given data.

Consider k (λd:e.(Id(D(w)) g) e), with Id(P)=λz:P.z. Give the
identity its introduction product. Reduce just the assigned input
to W. Then Id(D(w)) g has assignment D(w). Its next call has
assignment H(w,a), with an R sorting by §9. Reduce the lambda's
assignment and k's domain to e→b(a). Thus the displayed expression
has R sort e.

**The very first step in the annotation is decisive.** On No,
replacing D(w) by D⁺(w) makes **every reduct** of the expression
untypable in R. After contracting the identity we need only examine
g e, whose assignments all reduce from b(a). If the identity stays,
its applied result has only assignments reducing from D⁺(w).
The operator before e never becomes a lambda. By head factorization,
every assignment after e is below H⁺(w,a). But H⁺(w,a) ⇝ b(a).
Project that path against any alleged sorted reduct. This gives
a ⇝ path from the sorted reduct to a reduct of b(a), preserving the
sort. Drop all extra variables to contradict No. Here w may be any
normal term of the indicated type, so no calculation in w is needed.
On Yes reduce the body's assignment to V, as in §9. The original,
changed and fully unwrapped expressions have R sort e.

### Two independent omissions

Add p:ΠX:e.X→A after g,k, then X:e,x₁:X,x₂:X. Use distinct fresh
names. Take wᵢ=p X xᵢ. In the **written subject** the xᵢ occur
only in the displayed annotations.

    Dᵢ = D(wᵢ)           Rᵢ(q) = Id(Dᵢ) q
    M(q) = k (λd:e.q e)
    S = M(R₁(R₂(g)))     S₁ = M(R₁(g))     S₂ = M(R₂(g)) .

S contracts to each Sᵢ in one step. Each of the three has R sort e.
Indeed the inner application can take type W by reduction, and the
outer identity supplies its own Dᵢ as above. Each individual Dᵢ
even has the **same R-sorted reduct W**, mentioning neither xᵢ.
The expression M(g) is normal.

**Pointwise test.** An R-typable reduct of S omitting both xᵢ exists
exactly on Yes. The forward direction from Yes uses M(g) itself.
For the other direction allow arbitrary reductions inside the
annotations interspersed with either deletion.

* The surviving operators form a sublist of the two applied identities
  around g. Their annotations are independent reducts of the respective
  Dᵢ. An identity contraction returns its operand, with no effect
  on any other surviving annotation. Neither g nor a retained
  application to an operand can be a literal lambda.
* In each surviving annotation track the neutral occurrences p X xᵢ.
  These have no internal step and cannot supply a head redex.
  A step above them can copy or discard them. Replacing each tracked
  copy by a commutes with such a step, since the added p,X,xᵢ are
  fresh for Δ and a has only variables in Δ. Thus if xᵢ is absent,
  no copy survives and the resulting annotation is also a reduct
  of D(a). This simulates **syntax**. No typed substitution of a for
  a variable of type A is being assumed.
* If the list is empty, g e has assignments below b(a). Otherwise
  the outermost surviving identity gives assignments below D(a)
  before applying to e, hence below H(a,a)=U(a) afterwards. Either
  conclusion excludes the inner lambda by §9 on No, after dropping
  the extra declarations. This covers any R assignment of the whole
  reduct, regardless of reductions used in that proof.

Ordinary reduction types M(g) at e. Thus the two omissions have
the stated equivalence with the hidden test and both historical
endings still require exact recovery at that sort. The same argument
works with any positive number of nested identities, taking any
nonempty sublist in the positive premises. This does not bound
computations in their annotations. The [separate bounds on finite
reduction graphs](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/137#issuecomment-7729613739)
use other hypotheses. The [earlier one-redex construction](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/f96ad25393c8831648d65ecc7c7ed09f25e8312a/notes/2026-12-14-sole-redex.md)
already exploits the distinction between the domain and return
of an applied identity. Here it is the **change within the same
annotation**, with every intermediate annotation R-sorted, that
isolates the failed demand.

The [same finite check](../experiments/overnight-identity-r2/arguments.py)
replays C′ on both positive inputs, checks equality at the exact
open call, and checks 16 selected expressions and 40 one-step edges
per input for two identities. Each can have its old, middle or
common annotation, or be deleted. Additional reductions inside
data are deliberately not counted. These numbers describe selected
paths only.

**Remaining question.** In D(w) → D⁺(w) the call has generic operand
λ_:e.u. The later supply u:=a changes the assignment it can actually
take. An argument for transporting that **first** step through the
call to e must account for the sorting of the assignment of g e.
A sorted common annotation and any number of safe later erasures
are insufficient evidence for such transport. No instance of No
has been established.

## 12. Counting only the returns

Here is a bound for §7 and, conditionally, its sharpness. I use the
[earlier one-round argument](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/f96ad25393c8831648d65ecc7c7ed09f25e8312a/notes/2026-12-15-bounds-under-substitution.md#eighth-test-an-unconditional-obstruction-with-no-substitution-left).
That argument charges both formation premises of a lambda. We can
give *every* domain visit zero cost, keep a temporary declaration without
an R sorting, and distinguish one change from an arbitrary reduction.
The measure here is on a given R proof. The cycles of §2 concern
ordinary decorations across arbitrarily many subsequent steps.

Write ⇒ for one parallel beta step, including the identity. Use
[parallel projection](../research/claims/C006.md#parallel-projection).
If T ⇒ U and T ↠ V, then for some J we have V ⇒ J and U ↠ J.
It is the step **out of V** that costs at most one round.

Work first in any PTS. Present R on R-valid contexts with lookup and
axiom leaves, product, application, assignment reduction and the
following introduction, using a rule (p,q,s).

    Γ ⊢ A:p       Γ,x:A ⊢ b:B       Γ,x:A ⊢ B:q
    -------------------------------------------
                Γ ⊢ λx:A.b : Πx:A.B

This is equivalent by weakening and product inversion. Proofs of
ambient validity are required separately. Measure this tree as follows.

* All branches cost zero except the edge from an introduction to
  **B:q**. This edge costs one if B is not beta-normal, zero otherwise.
  Continue counting below a zero edge too.
* At an introduction obtained by weakening an introduction of a
  **closed normal lambda in the empty context**, omit the B:q branch
  from the count altogether. The closed introduction must actually be
  supplied. Its domain and body branches still count, including all
  introductions used to type arguments in the body. This convention
  is optional for the lower bounds. It will matter for the projections
  in §13.
* The rank is the maximum cost of a remaining path. Assignment
  reductions are free. A tree can use a different judgment for each
  occurrence of a term. No functional choice of sorts is implicit.

**Two bounds.** Suppose Γ ⊢R m:T by such a tree and Δ is R-valid
with the same names in order.

1. At rank zero, if corresponding declarations are convertible and
   m ⇒ n, then Δ ⊢R n:U for some T ↠ U.
2. At rank at most one, if each declaration changes by ⇒ and the
   subject stays m, then Δ ⊢R m:U for some **T ⇒ U**.

Thus a failure at an exact sort cannot first occur within these bounds.
The second assertion constrains the actual assignment, including at
nonliteral types. For both assertions the final sort premise of
historical EP is a separate obligation at a general target T.

### A temporary declaration

Use the displayed proof system also on D-valid ambient contexts,
calling it R′. A lookup there uses the given declaration. Both local
sortings in the introduction rule are still compulsory, as are the
sortings for products. No constructor builds a product or abstracts
over an unchecked declaration. In an R-valid ambient context these
trees give R, by induction, using the recovered domain proof before
entering the extension. Every R′ tree gives D by the usual soundness
proof for R. For assignment reduction use ordinary type correctness
and subject reduction, or the identity reduction of a bare sort.

Exact substitution works in R′. Given a D-valid target and R′ images
at the **exact** substituted declarations, induct on the tree. For a
local binder first substitute in its domain sorting, extend at that
sorted instance and lift the old images by weakening. The fresh variable
has the exact assignment. At application use composition of substitution
and at assignment reduction use compatibility. This use of R′ never asks
for an R sorting of the temporary declaration itself.

### Proof of the bounds

Prove 1 by induction on the tree, allowing D-valid Δ and R′ outputs.
Use a declaration join for lookup. Reuse axioms. For a trailing
assignment reduction join the answer with the requested assignment.
At a product recover both exact sorts in order. A retained application
uses a join on the domain alone, then compatibility on the return.

At a retained lambda the closed exception permits the original
introduction by weakening, since its subject cannot change. Otherwise
B is normal. Recover the exact domain sort at A′ and pass to Δ,x:A′.
Recover b′ at a reduct of B, necessarily B, and recover B:q on its
identity step. Introduce with the original rule.

At a contracted application write the original premises as

    λx:L.b : Πx:D.E         a:D          L ↠ D,  B ↠ E
    x:L ⊢ b:B                             b ⇒ b′, a ⇒ a′ .

The body proof comes by inversion through assignment reductions.
It has rank zero even in the closed exception. Obtain a′:V by induction,
where D ↠ V. Now Δ,x:V is **D-valid** by the original sorting of L,
ordinary context conversion and ordinary subject reduction. Induction on
the old body proof gives b′:F there, B ↠ F. Join F and E at J, lower
the assignment to J and substitute a′ exactly in R′. This gives

    b′[a′/x] : J[a′/x]          E[a/x] ↠ J[a′/x].

There is no appeal to R subject reduction. In particular the missing
R sorting of V cannot by itself stop this induction.

For 2 again use induction, with the same allowance for Δ. A lookup
uses the new declaration as it stands. A trailing reduction uses
parallel projection in the direction above. At application join the
two domains by ordinary reduction. Keep the function's returned
codomain, which differs from the original one by ⇒. Substitution of
the **unchanged** argument preserves this relation. Products recover
the two sorts. At introduction recover A:p and b:V under the new
declarations with B ⇒ V. The closed exception works as before.
If B is normal, use induction at B:q with V=B. Otherwise the proof
of B:q has rank zero. Apply **1** to B ⇒ V under the new extension.
We have V:q and can introduce at Πx:A.V. This is the required
parallel assignment. This proof would break if we only obtained an
arbitrary reduct of V.

The distinction is substantive. In [C106](../research/claims/C106.md)
even a change of the declaration h:D to h:D₀ is a single ⇒. Thus a
failure there needs at least two counted edges in **every** R proof
of the old term. We next show that two would suffice if the surrounding
context may contain two more variables.

## 13. A hidden product with a closed identity as its old return

Use Ω⁺ with its new e for the universal question, and separately ★
with e = ★ for the one-sort question. Fix any natural number n.
Write

    H = ΠX:e.X→X       i = λX:e.λx:X.x        G = H→e .

**Conditional sharpness.** Failure of the corresponding historical
EP is equivalent to the following data. All types in the first two
rows are closed. Write ⇀* for weak-head reduction, stopping at the
first product.

    ⊢R V:e         ⊢R W:e        V ↠ W
    V ⇀* e→M       W ⇀* e→N     M ↠ N
    M = g i        ⊢R g:G        g closed normal
    no reduct of N has any R type.

One may require rank zero proofs of V:e and M:e, and R sort e at all
complete developments of M through round n+4, including round zero.
The rank of a proof of W:e is unrestricted. The new content is the
**same two paths** out of V with these bounds, including R validity
at W. [C092](../research/claims/C092.md) already gives late loss in
a closed identity problem and [C100](../research/claims/C100.md)
gives arbitrarily long delays. A bad reduct of some g i alone does
not supply W with the required first product.

**Why this would refute EP.** In the one-variable context v:V,
reduce the assignment of v to e→M. This gives v e:M and a rank at
most one proof of λd:e.v e at e→M. In v:W that same subject has
the ordinary typing by context conversion. But every assignment of
v e in R reduces from N by [C068, head factorization](../research/claims/C068.md#which-product-is-relevant).
An introduction would sort a reduct of N. Remove d and v by
strengthening. This contradicts the exclusion, whatever rule or
sort the new introduction tries. Both historical endings require
some R typing of the exact subject. Also N:e in D by M:e and
ordinary reduction. There both endings would require N:e in R.

There is a lower bound for **all paths**, including those that change
the head computation. If V reaches an R-sorted V′ in j ≤ n+4 parallel
rounds, project them against V ↠ e→M. Then V′ reduces to e→M′ with
M ⇒ʲ M′. By [C007](../research/claims/C007.md), M′ reduces to the j-th
complete development of M. Use that sorted return to type the same
lambda under v:V′. Thus no such path can already reach W. No R
validity of the intermediate declarations is needed.

### Getting the two paths

Suppose historical EP fails. Use [C106](../research/claims/C106.md)
and §9 with its closed unary identity. To keep the two identities
distinct, write

    J  = ΠX:e.ΠF:X→e.Πx:X.F x
    J′ = ΠX:e.ΠF:X→e.Πx:X.F ((λv:X.v) x)
    D = J→J′      D₀ = J→J      a = λs:J.s .

Take h:D ⊢R b(h):e with no R-typable reduct of b(a). The C106 loss
of all sorts implies this by ordinary reduction and recovery of
[some sort](../formal/FrontierResearch/ProductHead.lean#L51-L59).
In particular this use of C106 does not assume its subject normal.

Run the [C088 representation](../research/claims/C088.md#2-a-change-of-type-in-normal-syntax)
on D and then b(h), with the normal derivations of §1. Use the
**first unsuccessful cast** alternative of §1. We recall the
precise split because assuming that every closed supply has a
sorted reduct would assume [Six](../research/claims/C103.md).

* Keep a normal telescope Z with normal proofs of all declaration
  sortings. Its closed normal actuals q have R assignments convertible
  to the successively specialized declarations. Each new actual is
  a projection λz:C.z q with C=ΠZ.X, referring only to the previous
  list. The generic X:e is normal with a normal proof and has a
  product at its root, including at least the dummy binder. At the
  proposed cast, if X(q) has an R-typable reduct T, product inversion
  supplies a sort t for T. The spine z q has assignment X(q) by
  successive domain joins, so one can introduce the projection at
  C→T by (e,t,e). This is convertible to its desired declaration.
  If there is no such T, stop with E=X and N=E(q).
* If all needed casts succeed, the normal local declaration h:D′
  satisfies D′(q) ↠ D. The normal E:e under Z,h:D′ satisfies
  E(q,h) ↠ b(h) with h still a variable. Both generic sortings have
  normal proofs. Take N=b(a). The closed list q,a fits Z,h:D′ up to
  conversion since a:D₀ in R and D ↠ D₀.

This is a finite case distinction using classical logic. At no point
is absence of a reduct being decided by search.

For either list write L for the generic telescope (Z or Z,h:D′),
and c for the actual list (q or q,a). Use n unused initial binders
of type e before L, with actuals e. For any fitting list t in the
ambient context put

    K = Π(_:e)ⁿ.ΠL.e                 B = λ(_:e)ⁿ.λL.E
    r(t) = λz:K.z e … e t           g(t) = λp:H.p (K→e) r(t) B
    M(t) = g(t) i .

Here t is a list of terms, and z receives exactly n padding
arguments before that list. As in §1, B:K and r(t):K→e by R,
hence g(t):G and M(t):e. In the generic requests below all members
of t are normal. The first four complete developments of M(c) give

    i (K→e) r(c) B,    (λx:K→e.x) r(c) B,    r(c) B,    B e … e c .

Each is R-typed at e, including the last by successive domain joins.
The next n developments remove one unused binder each. The rest of
the list has not yet been supplied by contraction. Each intermediate
application still sorts by the same joins. This delay only uses the
unused binders. It does not change the rank calculation.

Set M=M(c). The declarations are as follows. In the first line use
the variables of Z as the list in the generic M. In the second keep
the previous q **closed** and supply only the last variable generically.

    stopped    V = (λZ. e→M(Z)) q           W = (λZ. e→E) q
    finished   V = (λh:D. e→M(q,h)) a       W = (λh:D. e→b(h)) a .

In the stopped case Z cannot be empty on a failure. In the finished
case h:D fits the open request because D′(q) ↠ D. The outer supply
of a uses D ↠ D₀. Thus both declarations have R sort e. For V ↠ W
compute the identity call **before** supplying the outer variables.
This reaches E in the first line, and E(q,h) then b(h) in the second.
For the first product of V do the opposite. Supply the outer variables
by head contraction and stop at e→M. The same calculation for W
stops at e→N. Computing inside M gives N. Nothing here asserts that
all intermediate declarations between V and W are R-sorted.

### Checking the rank

Normal derivations cost zero since all their return types are normal.
Each projection in q has a closed normal introduction. Its written
domain C has a normal proof. Its **body** uses only a lookup,
applications, earlier projections, and assignment reductions, hence
costs zero by induction on the list. The possibly expensive proof
of T:t at this closed introduction is where §12 omits a branch.
The unpruned proof really does require that sorting. The identity
a has a normal proof.

The construction of M(t) uses B and K with normal proofs. The open
or closed r(t) and g(t) both have literal return e. Thus M(c),
M(Z) and M(q,h) have rank zero proofs. The same holds for D:e,
including the identity at X. The outer abstractions of V return
e or normal products ending in e. This proves both rank bounds.

For the upper tests of §1 the extra actuals are harmless too. A
padding e accepts no argument. At the requested type convertible
to D₀ the closed a accepts a lower first argument by returning it,
then uses its lower test. The empty test uses its closed R typing
and an assignment join. Thus the earlier projection argument for
r still works, and the three arguments of p in g remain upper.
This does not assert that any such loop has been found.

## 14. Exact costs at the hidden product and the fixed declaration

Continue with the hypotheses of §13. **All rows below are conditional
on failure of the relevant EP.** The table gives the least possible
rank of an input R proof exhibiting the stated failure. Only the
proof of the judgment is counted, with context validity separate.
The exclusions are for *all* R assignments, regardless of rank.

| Allowed change | Least rank | Witness |
| --- | ---: | --- |
| Arbitrary pointwise reduction of declarations, unchanged subject | 1 | §13, one variable |
| One beta contraction of the subject, fixed context | 1 | A direct call below |
| One beta contraction of one declaration, unchanged subject | 2 | A bound variable under an identity |
| The fixed change h:D to h:D₀ of §7, unchanged subject, two other variables allowed | 2 | The fixed predicate below |

For the first two lower bounds use §12 part 1, and for the last two
use part 2. The subject in the first three rows can be normal at
the end. In the fourth row even recovery on a further reduct fails.
The first row was proved above. Here are the remaining upper bounds.

In the R-valid context

    y:W,    k:(e→M)→e

write b(z)=k (λd:e.z e), using fresh names. This is new notation
local to this section. Under z:V one has b(z):e at rank one by the
old return M. But b(y) is normal and untypable by §13 and strengthening.
In particular

    (λz:V.b(z)) y  →  b(y)

has input sort e at rank one. The domain proof V:e has rank zero,
the stored type e is normal and V ↠ W suffices to apply. This gives
the second row and the [C029 substitution failure](../research/claims/C029.md)
for this pair. Typing the argument is lookup. Validating its
declaration W is a separate, unbounded cost.

### A single step with a bound variable

Use Iᵥ = λz:V.z and put

    P = (λu:V. e→b(Iᵥ u)) y       Q = (λu:V. e→b(u)) y .

These have R sort e. The change P → Q contracts just Iᵥ u with
the bound variable at its **exact** declaration. In particular no
contraction in V is part of the step. Under u:V or at the actual
y:W the identity can keep its output V. Hence b(Iᵥ y) has R sort e
at rank at most one. At the identity the return proof V:e has rank
zero. At the lambda under k the return proof M:e has rank zero.
These visits are on different branches.

Extend by z:P. At its first product use the assignment b(Iᵥ y)
for z e. This gives λd:e.z e at rank at most two. Change only z
to z:Q. The first product is now e→b(y). Any R introduction would
sort a reduct of b(y), impossible. This proves the third row with
an R-valid context on each side. The same calculation recovers the
single exact step of §11 without needing any unused arguments.

### The fixed declaration

Use the **same** D,D₀,J,a as in §13. Extend the two-variable context
by h:D. Define

    F = λz:V. e→b(z)            U = λs:J.λd:e.h s V F y e .

Here F:V→e has a rank one proof, and h s:J′. The call up to y has
assignment F (Iᵥ y), via a join at V for y:W. Reduce that assignment
to e→b(Iᵥ y) and apply to e. Its rank one sorting from above licenses
both introductions in U at rank at most two, using the mixed product
rules. The two stored types are b(Iᵥ y) and e→b(Iᵥ y). Each sorting
has rank at most one. Count the body branch of the outer introduction
at cost zero.

After h:D₀, every reduct keeps h s as operator and uses some reduct
of V and a reduct of F. After supplying a for h, the operator is
a s or s. Its assignments in all cases reduce from J, by lookup
or by inversion of the identity. It cannot become a lambda. The
arguments y and e do not change. As in [C106](../research/claims/C106.md#why-allowing-any-typed-reduct-does-not-help),
project each product assignment at application. After y, every
assignment reduces from F y. This remains true when the two copies
of V in the subject reduce differently. The first product of F y is
e→b(y). Thus every assignment after e reduces from b(y). The lambda
at d would sort that normal term. Strengthen past the extra variables
to contradict the same exclusion. This proves the last row and the
additional loss after the closed unary identity. The lower bound in
this row concerns the **open change**.

In every row the new judgment has an ordinary proof by context
conversion, ordinary reduction or substitution with ordinary conversion.
At a sort either historical ending would recover the sort exactly.
At a product assignment even the weaker necessary typing fails.
This is a conditional reduction for the historical question alone.

### Checks and limits

[Positive examples](../experiments/overnight-identity-r2/returns.py)
use the two constructions in §13 with 0 and 7 padding binders.
They obtain ranks 1, 1, 2, 2 in table order and check both sides
of all four changes. The examples **all succeed** after the change.
The first has a projection at C→((λx:e.x) e) whose requested
codomain is the twice delayed e. Reducing the given assignment
cannot reach it. Counting the omitted branch really changes the
rank here. The second uses a normal representative D′ with
D′(q) ↠ D. A separate formation uses the second product output
and then the mixed rule. These calculations check selected trees,
never minimality or failure. An initial control mistakenly tried
to supply λw:(e→e).w e at Πw:(e→e).w e. Its codomain is e. The
checker rejected it. The test now uses a variable at that product.

**Lean question.** Can a competing path of j rounds reach a bad
declaration if the j-th complete development of the old return is
sorted? A Lean 4.33.1 stdin test `noEarlyChange` gives the five-node
term an R typing from

    V ↠ e→M,    V ⇒ʲ W,    W:e in R,    devʲ(M):t in R,

assuming e:e, (p,e,e) for every p, and (e,t,s) for some s.
It uses [project](../formal/FrontierResearch/Parallel.lean#L35-L41),
[bound](../formal/FrontierResearch/Delay.lean#L11-L20) and
[applyAtSort](../formal/FrontierResearch/SortArgument.lean#L22-L27).
The development of e→M is e→devʲ(M) by renaming. Reduce the
assignment at W to that arrow and introduce at the available sort.
The reported axioms were `propext` and `Quot.sound`. This one
calculation used existing imports at
[the earlier revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3).
It does not certify the rank theorem, witnesses, exclusion of R
typings or any historical EP result.

**Next test.** Could one iterate the rank-one result by finding
another low-rank proof, perhaps after further reduction, after each
change? A test must consider *every* proof, including ones that
lower the return at an identity introduction.

## 15. One exact identity can permanently raise the minimum rank

**No, even if a further reduct is allowed.** This time there is no
assumption of EP failure. In ★, and by inclusion in Ω⁺, for each
n ≥ 0 there is a closed R-sorted declaration P changing to another
R-sorted declaration Q by **one beta contraction**. For the fixed
subject λd:e.v e the following hold.

* In v:P the minimum rank is one.
* In v:Q it is 2n+1. In **every** R-valid v:Q′ with Q ↠ Q′
  it is at least 2n+1 whenever there is a typing.
* Every reduct of Q still has a further R-sorted reduct whose
  declaration gives the subject a typing.

Thus neither looking for a cheaper proof nor reducing the new
declaration further can justify iterating §12 by a fixed bound. The
term responsible for the jump is itself a closed identity test. The
calculation uses the [C018](../research/claims/C018.md) family from
§5. For other proof measures compare the earlier [increases with
exact cuts](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/f96ad25393c8831648d65ecc7c7ed09f25e8312a/notes/2026-12-15-retaining-exact-arguments.md#arbitrary-jumps-in-a-single-complete-development)
and [counts of introduction rules](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/ff8aa3bcfc9ff24c6d5a822ebf71eeed8767d337/notes/route-a-front.md#bound-with-arbitrary-implementations).
The permanence here is of a lower bound on nested **return** visits,
not of lost typability.

### Two forced visits per copy

Use the [applied frame of §5](#a-counterexample-to-completeness-of-the-first-two-exemptions).
With every occurrence of T written out, put

    A = e→T                  B(w) = T→ρ (λs:e.w e)
    F(T) = Πv:A.Πρ:(A→e).Πj:(Πw:A.B(w)).
           Πk:((e→B(v))→e). k (λd:e.j v) .

If T:e has a proof of rank r, then F(T):e has one of rank at
most r+2. In B(w) use w e:T and introduce at A. This costs at most
r+1. Use ρ at its declared type, form B(w), and repeat for B(v).
The outer lambda at j v costs at most r+2. All product and application
edges are free. If T is normal and r=0, every return here is normal
and the cost stays zero. Weakening under the binders uses the same
trees with the enlarged ambient context.

Conversely suppose T is closed with **no normal form** and every
typing of any reduct of T, even under extra declarations, costs at
least r. Then the analogous bound for F(T) is r+2. Indeed the copies
of T may reduce independently. The products and the final k-application
stay in place. Its lambda argument requires a sorting of the assignment
of j v. By inversion on the application and on the declaration of j
this assignment must be

    T₁ → ρ (λs:e.v e)                 T ↠ T₁ .

There is no new redex when replacing w by the variable v. Thus the
first return cannot be normal. Its sorting requires the inner lambda
at v e. Invert v's declaration to see that its return T₂ is **also**
a reduct of T, possibly different from T₁. It too cannot be normal.
Neither lambda is closed. Both return edges on this one path count,
and the sorting of T₂ costs at least r. This uses no uniqueness of
sorts. F(T) has no normal form since a copy of T persists. Induction
gives at least 2n for every typing of every reduct of Fⁿ(T).

### An actual single contraction

Take g₀ = λp:H.c(p) from §5's applied family with 18,175 projections.
Then c(p) is normal and has a rank zero R proof at e under p:H,
by the projection calculation of §13. The closed C=c(i) still has
a rank zero proof by typing the spine starting with i:H. It reduces
to the applied seed T₀. The seed has no normal form since Tⱼ unfolds
to F(Tⱼ₊₁) at every index. A normal form would contain arbitrarily
many nested products by confluence. Hence C has no normal form
either. Every reduct of C has a further reduct of R sort e by §5.

Use the single redex

    S = (λp:H.Fⁿ(c(p))) i   →   U = Fⁿ(C) .

The closed function and argument are normal and match **exactly**.
We have S:e at rank zero and U:e at rank 2n, and all proofs at
every reduct of U cost at least 2n. For recovery from an arbitrary
reduct, join the finitely many independently reduced copies of C.
Take a further R-sorted reduct at e and use it in every copy. The
same frame calculation works. Nothing outside these copies can
contract.

Finally use the two hidden products

    P = (λu:e.e→u) S         Q = (λu:e.e→u) U .

They have R sort e and the one contraction is inside the argument.
They first expose e→S and e→U. At either declaration give v e the
displayed return and introduce. Conversely every possible assignment
reduces from that return, also for any further reduction of the
declaration. Both S and U have no normal form, so the introduction
itself costs one in addition to the necessary sorting. This proves
the claimed minima. The common-copy repair also proves the third
assertion, whether or not the outer call has contracted.

**One fixed input as well.** Start instead with (λu:e.e→u) T₀.
For each n reduce inside the argument to Fⁿ(Tₙ), by unfolding
every copy at each stage. All declarations along this path have
R sort e by §5. The same subject remains typable at **every** step.
At these later declarations even taking any further reduct cannot
lower the cost below 2n+1, by the two-visit argument with base Tₙ.
Thus a fixed hidden input admits no uniform rank bound along its
future. This is compatible with the finite graph of §5. Its extra
exemption constructs proofs of arbitrarily large §12 rank.

**Falsification control.** The [small replay](../experiments/overnight-identity-r2/returns.py)
replaces c(p) by p (e→e) (λz:e.z) e. For n=0,1,2,3 it checks ranks
1,3,5,7 on the changed side for the indicated trees. Upon reducing
**this** base to e the same checker gets rank zero. This explains
why merely counting a nonnormal return in a selected derivation
does not prove a lower bound. The permanent calculation above uses
lack of a normal form and inversion of all possible proofs. The
script does not expand the 18,175-parameter telescope.

## 16. One exact substitution before the hidden declaration

There is a second way to try to avoid the increase. Keep an exact
substitution as a proof step, often called a *cut*. Then the open
proof need only be counted once, before substitution. In §15 this
gives a rank zero proof of U directly. But for §12 even **one**
such step at the fixed identity can reintroduce the whole problem.

Use Ω⁺ or ★ as in §13, with H and i unchanged. The following two
tests are each equivalent to the corresponding historical EP. The
rank in this section is exactly §12's. The
[earlier analysis of cuts](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/f96ad25393c8831648d65ecc7c7ed09f25e8312a/notes/2026-12-15-retaining-exact-arguments.md#fourth-test-how-to-count-a-cut-when-its-conclusion-is-a-lambda)
uses another count. It separates a change beneath a later declaration
from the use of a substituted lambda as a function. Here both issues
can occur on **the same input**, conditionally on EP failure.

### The two tests

Work with a single variable p:H. Use expressions X(p) and m(p) of
R sort e with rank zero proofs. Require

    X(p) ↠ e→m(p),     m(p) normal,     X(p) has exactly one redex.

Take any closed W:e in R with X(i) ↠ W. In both tests the input
R derivation genuinely exists, including all its sort premises.

1. Under p:H,z:X(p), take λd:e.z e at e→m(p). Supply i exactly
   for p with just the one later declaration z. Then reduce that
   declaration from X(i) to W. Does λd:e.z e still have any R type?
2. Instead introduce the outer lambda first. At p:H take

       f(p) = λz:X(p).λd:e.z e     :     X(p) → e → m(p) .

   Supply i by a single exact cut on the **last** variable. In
   y:W type f(i) y by reducing just the assigned domain. Does the
   immediate root contractum have any R type?

The open trees in both tests have rank zero. Use the open sorting
of m(p), normal on the nose, at both introductions. In test 2 the
cut result is the **function** of the only application outside the
open proof. Give a cut the maximum rank of its premises including
the formation of H. This entire input proof then has rank zero.
Both tests ask for the same five-node term in the same one-variable
context up to naming. It is normal, so allowing a further reduct
makes no difference. By exact substitution and ordinary conversion
or ordinary subject reduction, it has ordinary type e→m(i). Either
historical ending would supply the requested typing. The printed
orientation is not involved.

### Why one open redex suffices

If EP fails, use the two cases in §13, including the same **W**.
Let L be the full generic telescope in that proof and c its full
closed list. It is nonempty in both cases. Take K=ΠL.e, B=λL.E,
and use fresh bound variables. There is no need for padding here.
Write L also for its list of formal variables.

    r(t) = λz:K.z t             u(p,t) = p (K→e) r(t) B
    m(p) = u(p,c)               X(p) = (λL. e→u(p,L)) c .

All members of c are normal. In each of X(p) and m(p), p occurs
once, at the head of the same three-argument call. In the spine
applying the telescope abstraction only the first application is
a redex. All annotations of L are normal. The generic arguments
to p are normal. Even when the earlier parameters of c fail to
match their requested assignments exactly, §13's domain joins
give rank zero proofs of X(p):e and m(p):e. Contracting the outer
spine to the first product gives e→m(p), a **normal form**.
Thus X(p) is weakly normalizing. No normalization of all of its
reduction sequences has been used.

At X(i) compute the inner u(i,L) first. It reduces to E by applying
B to the still generic variables. Thus

    X(i) ↠ (λL. e→E) c .

In the stopped case this **is** W. In the finished case L ends in
h:D′ and c ends in a. Supply just the preceding list q. Under the
last lambda reduce D′(q) to D and E(q,h) to b(h), reaching W
without applying that lambda to a. Thus in both cases **the last
outer argument stays in place**. No proof is needed at intermediate
declarations. The old product of X(i) returns m(i), which is
R-sorted by exact substitution. The first product of W returns N,
with no R-typable reduct. This refutes both proposed tests by §13.

Consequently allowing just this one cut below a local declaration,
or at a function position immediately before a root contraction,
in the respective rank zero conclusions of §12 would suffice to
prove historical EP. This says nothing against exact R substitution
itself. Indeed f(i) has a cut-free proof of rank at most **one** in
the displayed construction. Use the actual m(i):e of rank zero at
both introductions. The open test and the direct call do not assert
failure of the original supplied judgment.

### A necessary failure of lifting

On the negative side something stronger than failure to lift a
particular reduction is necessary. There is **no** open expression
Y(p) convertible to X(p) such that W ↠ Y(i). This excludes all later
reducts of W as well. Indeed confluence would give Y(p) ↠ e→m(p)
since that is a normal form. Then W ↠ e→m(i). Its sorted return
would answer the test. The same argument works if the path starts
from any proposed reduct of W. The [two positive controls](../experiments/overnight-identity-r2/returns.py)
show why this exclusion alone cannot suffice. Their W first returns a
literal product. Every later product exposure still has a product as
its return. But m(i) is an application, so neither W can reach
e→m(i). Both tests still succeed. The script checks the one open
redex, the two redexes after specializing, the retained last argument,
both ways to perform the exact cut and the final five-node typing.

The remaining question is whether the actual first product of
W always has a sortable return when the last argument is retained
in this manner. It is insufficient to sort the normal return in the
open declaration or to sort its exact instance m(i).

## 17. One root redex and two fixed identities

**Question.** Does §16 need an unbounded outer spine, a domain
depending on the problem, or a bound variable used as a function
inside that spine? No. There is also a version of the §1 self-loop
with **two fixed arguments and a third of fixed type**. The obstacle
left by both tests is a change in the speed of reduction of two
copies of the same declaration. The following is an ordinary proof
in Ω⁺ for the universal historical question, and separately in ★
for that system. In particular it does not assume Six.

Write J, J′, D, D₀, a as in §13. Use t:H to form

    J[t] = ΠX:e.ΠF:X→e.Πx:X.F (t X x)
    S[t] = J[t] → J[t]        a[t] = λs:J[t].s
    K    = Πt:H.S[t] → e      r    = λk:K.k i a .

These are fixed normal expressions. In R we have S[t]:e, a[t]:S[t],
K:e, a:D₀ and r:K→e. Indeed J[i] reduces first to J′, then to J.
Thus S[i] reduces to D by two steps on the left and **one** on the
right, then to D₀. Reduce the assigned domain of k i to D₀ when
typing r. No eta rule is used.

Let T vary over closed normal terms with T:K in R. For p:H set

    m(p) = p K T p a[p]
    X(p) = (λh:S[p]. e → p K T p h) a[p]
    g    = λp:H.p (K→e) r T .

The application to h has **constant return e**. There is just
one h in this open declaration. The operator does not mention h.
The argument a[p] meets the domain exactly. There is just the one
redex, at the root, contracting directly to the normal e→m(p).
There are four occurrences of p in X(p). The single occurrence of
p in §16 was a different restriction. We also have g:H→e in R.
Here p occurs once in g and nowhere in its three arguments.

### Equivalent tests

Historical EP is equivalent to each universal assertion below.
In the second test quantify over every displayed reduction and b.

1. Every reduct of g i has a further reduct of R sort e.
2. Suppose

       T i ↠ λh:D.b(h)       h:D ⊢R b(h):e .

   Put W = (λh:D.e→b(h)) a. In y:W the normal λd:e.y e has
   some R typing.

Both equivalences still hold if one tests **only** T upper at K
as in §1 with a rank zero R proof as in §12. Then the three
arguments of p in g are upper, and X(p) and m(p) have rank zero
proofs. In test 2 one may additionally require b(h) to have **no**
R-sorted reduct under h:D₀. An equivalent test without this extra
requirement asks for some R-sorted reduct of b(a).

To see the links to the original problem, all of

    X(i) ↠ W → e→b(a)         g i ↠ T i a ↠ (λh:D.b(h)) a → b(a)
    X(i) → e→m(i)             m(i) ↠ T i a

are raw reductions. On the path to W keep the outer redex.
Reduce S[i] to D and a[i] to a. Under the binder reduce
i K T i h to T i h, then use the given path and apply to the
still free h. W:e in R by the stated sorting of b and D ↠ D₀.
No R sorting is needed at interior points of the path.

The **first** product of W returns b(a). By
[C068](../research/claims/C068.md#which-product-is-relevant)
every assignment of y e reduces from b(a). An introduction forces
a sorted reduct, after removing d and y by
[unused-variable removal](../formal/FrontierResearch/Thin.lean#L116-L128).
Conversely a sorted reduct at any s suffices by (e,s,e).
The ordinary typing of this lambda at e→m(i) follows from
X(i):e, m(i):e and conversion, exactly as in §16. Either historical
ending supplies some R typing. At g i and all its reducts the
ordinary sort is e. Both endings require R sort e there by §1.
This proves necessity and accounts for the sort premise of the last
expansion. The [printed direction](../research/claims/C001.md)
remains separate.

### A common way to force loss

Suppose historical EP fails. We construct one T and one b for
which both assertions fail. In both constructions b begins with
Πs:J. In a checker argument it contains a lambda of the form

    λd:e.h s A L v e         L = λw:A.e→C(w) .

Here A:e, C(w):t₀ under w:A in R, and v has an R assignment
convertible to A. Write I_A for λw:A.w. Under h:D the prefix
ending at v has assignment L (I_A v), reducing to e→C(I_A v).
Keep the output A when typing I_A v and join just the domains.
Thus C(I_A v):t₀ by exact substitution. This gives the lambda
type e→C(I_A v). Its sort is e even when t₀ differs from e.

Now change h to type D₀ or substitute a. In either case **every**
assignment of **every** reduct of the body reduces from C(v).
Indeed h s or a s cannot become a lambda, and tracks J in the
sense of [C106](../research/claims/C106.md#why-allowing-any-typed-reduct-does-not-help).
With a s this includes leaving the identity redex intact. For each
argument, application inversion and weak-head product factorization
give the instantiated codomain followed by reductions, allowing
reductions in every copy of the argument. After A, L, v the bound
is L v. Its first product is e→C(v), so the last e forces the
stated bound. This is precisely the use of
[Track.neutral](../formal/FrontierResearch/FixedPredicateTrack.lean)
and does not require that v be a variable.

A sorted reduct of the whole checker product would type a reduct of
the lambda. Invert the products and the application headed by the
bound checker variable, which is never replaced. Reopen reduced
declarations at the original sorted ones by assigning each old
variable its reduced type. Then inversion at the lambda supplies
a sorted reduct of C(v). Remove d and the checker variable by
Thin.drop. With v closed, remove s and any remaining h the same way.
With v bound after s, remove the older variables by packing the
closed telescope as in
[C095](../formal/FrontierResearch/SingleChangePack.lean#L76-L106),
using e→C(I_A v) as the sorted precursor of e→C(v), and strip
the dummy binder. In each case below this is impossible. This
proves simultaneous loss in h:D₀ and after substitution of a.

### Constructing T if the representation finishes

By [C095 and C106](../research/claims/C106.md#how-a-failed-change-reaches-these-exact-types)
choose closed A:e and Y:e in R with A ≡ Y, and w:A ⊢R C(w):t₀
with C(z) lost under z:Y. Use L as above. In t:H,h:S[t] take

    V(t,h) = Πs:J[t].Πz:Y.Πk:((e→C(t A z))→e).
                 k (λd:e.h s A L z e) .

The occurrence of t in the return is important. The domain join
gives t A z:A, and h s:J[t] gives the assignment L (t A z) after
the next three arguments. Thus V(t,h):e in R. Define b(h) by
replacing J[t] here by J and t A z by I_A z. Then V(i,h) ↠ b(h),
and b(h):e under h:D by the common calculation with v=z.
The checker matches exactly. The required loss is C(z) under z:Y.

Apply the [C088 construction](../research/claims/C088.md#3-normal-representatives-of-ordinary-judgments)
as in §§1 and 13 to this ordinary judgment of V. Start with the
literal normal **local suffix** t:H,h:S[t], not two new
parameters to be supplied by closed projections. Its formation
proofs are normal. Insert Z before both variables. Keep the first
unsuccessful cast alternative below. On success we have a normal
derivation of Z,t:H,h:S[t] ⊢ E:e and closed normal projections q
with E(q,t,h) ↠ V(t,h). Put

    K₁ = ΠZ.K           B = λZ.λt:H.λh:S[t].E
    T  = λt:H.λh:S[t]. t K₁ B q t h .

In this notation q stands for a list of arguments. Both occurrences
of t after the two lambdas are necessary in this construction.
The outer head t makes T normal. In R, B:K₁ and K₁:e. The q fit
successively by the joins in §1, giving T:K. Reduce T i under
the remaining binder, with the annotation S[i] reduced to D.
The body reaches B q i h, then E(q,i,h), V(i,h) and b(h).

### Constructing T if the representation stops

At the first unsuccessful cast we have Z′ ⊢ X:e in a normal
derivation with X(q′) lost. All declarations of Z′ are the
projection requests of §1. Use the **shorter product** induction of
[C104](../formal/FrontierResearch/NormalLossThree.lean#L47-L65).
If the product over the last variable still has a lost instance
at the preceding list, replace the problem by that shorter one.
All the new generic products have normal proofs at e. Empty lists
succeed. Hence at some last variable we have

    Z,x:A₀ ⊢ E₀:e             q = τ,c              E₀(τ,c) lost
    A₀(τ) ↠ A                E₀(τ,w) ↠ C(w)
    ⊢R A:e                    w:A ⊢R C(w):t₀ .

Here A₀ and E₀ have normal formation proofs and Z,x:A₀ is the
part of Z′ retained. The second line and the last two sortings
come from a sorted reduct of (Πx:A₀.E₀)(τ) by product inversion.
There is a small extra point about e. The last declaration A₀ is
P→Y₀ for a **closed normal** P with normal proof P:e.
Thus A is P→Y₁ with P unchanged. Whatever sort the inversion
found on the right, we can reform this product at e. There is
no change of the last projection c, which has an R assignment
convertible to A. This avoids the recoding for general supplies
in [C104](../research/claims/C104.md#two-adjacent-rounds-independent-of-telescope-length).
In particular all members of q still have the §1 upper evidence.

Use L as before, now with this A and C. Let

    Eₜ       = E₀(Z,t A₀ x)
    Yₜ       = ΠZ.Πx:A₀.e→Eₜ
    Pₜ       = ΠZ.Πx:A₀.(e→Eₜ)→e
    L₀       = λw:A₀.e→E₀(Z,w)
    N(h,s)   = λZ.λx:A₀.λd:e.h s A₀ L₀ x e
    u(t,h)   = Πs:J[t].Πk:Pₜ. k τ c (t Yₜ N(h,s) τ c)
    T        = λt:H.λh:S[t].u(t,h) .

Z in an expression denotes the formal variables. L₀ is formed
over Z. The substitution in Eₜ uses a normal neutral of exact
assignment A₀, hence preserves the normal proof. The calculation
at h s gives e→Eₜ from L₀ (t A₀ x), justifying N(h,s):Yₜ.
The two spines receiving τ,c match at the very same e→Eₜ(τ,c).
Thus T:K in R, normal. Crucially **λd is inside** the generic
lambda list. It does not require a sorting of the specialized
Eₜ(τ,c). Putting it outside would introduce an extra return to
check for arbitrary lower inputs t.

Take P₀ here to mean Pₜ with E₀ in place of Eₜ. Use

    b(h) = Πs:J.Πk:P₀. k τ c (λd:e.h s A L c e) .

After T i reduce S[i] to D, the binder of s to J, and Pᵢ to P₀.
Reduce i Yᵢ N(h,s) to N(h,s) and supply τ,c. Under λd reduce
A₀(τ) to A, and both parts of L₀(τ) to the corresponding parts
of L. This yields λh:D.b(h). There is **no** appeal to R subject
reduction. Type b from scratch. In h:D the common calculation
with v=c gives the argument type e→C(I_A c). The checker expects
e→E₀(τ,c). Both reduce to e→C(c), so the application returns e.
The sorted assignment used for introduction is the former,
before the join. Under h:D₀ or after supplying a, the common
argument forces a sorted reduct of C(c), already a reduct of
the lost E₀(τ,c).

### Rank and the positive argument tests

Both terms T are normal and all introduction returns in the
displayed open constructions are normal. This includes Eₜ at d
in N(h,s). The reductions of assigned products in applications
have no cost in §12. For each closed projection use the actual
R sorting and the rank calculation of §13, including §12's
exception only at a closed normal introduction. This gives
rank zero. No rank bound on b is needed.

For clarity, the upper claim is about C033's **unbounded** tests.
The normal formation proofs give upper arguments by §1. Products
at sort e with these proofs are also lower. The closed projections
are upper at their requested assignments by §1. They retain this
property under the permitted renamings and conversion. Use the
following abstraction argument throughout. For a nonempty list
of lower arguments use its first argument as the image of the
bound variable and continue on the body. For the empty test
repair the domain at its sort, use the fresh lower variable at
the old domain by conversion, and repair the body assignment
and its sorting as in §1. This needs handling of the codomain
sorting under the lower images. Here it is supplied by normal
proofs or a literal e. It does not require any of the projections
to be lower.

* In the finished case with t,h lower, t K₁ B q t h has a
  lower head and upper arguments. Its final assignment e suffices.
* In the stopped case take t,h lower. For the products first
  repair J[t] and Pₜ, with s,k fresh lower variables in the
  repaired extensions. With lower images also for Z,x,d, the
  call h s A₀ L₀ x e has lower head and upper arguments.
  Its assignment is convertible to Eₜ, whose sorting is handled
  by the normal proof. Thus N(h,s) is upper by the abstraction
  argument, including every partially supplied prefix. Then
  t Yₜ N(h,s) τ c is lower at its ordinary assignment. This
  makes the final call at k lower at e. In particular the
  assignment e→Eₜ(τ,c) of the checker argument only needs an
  **ordinary** sorting for this list test. One cannot simply
  assert it has a cofinal R sorting.

This proves T upper in both cases. Also r is upper since a lower
k takes the two upper identities, and K→e has a normal formation
proof. Hence g is upper by the same argument. The §1 test at
(∅,i,H) now has the list K→e,r,T. All three types and the first
two terms are fixed. The last term T is the only input. With
the lost b(a) this gives the claimed self-loop and completes
both reverse implications, conditionally on historical EP failure.
No failing T has been exhibited.

### Checks and remaining issue

[fixed.py](../experiments/overnight-identity-r2/fixed.py)
checks two positive instances. Both use two actual projections.
The first supplies a neutral generic family before converting
its application result. The second has a last domain depending
on the first projection and reduces the domain and the predicate
after the shorter list. Both check the forward paths to the exact
operator, W and its first product, and both succeed even in the
changed context. The script also types W with D formed at a
different output sort and uses a mixed rule. Its selected proof
for a[i] keeps the nonnormal J[i] return and costs one. This
does not give a lower bound. One can instead lower the variable
assignment to J and use J[i]→J, joining just the input at the
outer application.

Synchronous complete development of S[i] goes through J′→J′
to D₀. It skips D. An argument relying on synchronizing both
copies would have to handle the requested reduct at a different
speed. In particular, an R sorting of (λh:D₀.e→b(h)) a would
already sort b(a) by exact substitution. The proof gives a
sorting only with the right copy still delayed. These finite
checks establish neither the upper tests nor a negative typing
judgment. Can loss be excluded at the delayed declaration itself?

## 18. A hidden product with at most five contractions

Can the hidden problem in §17 already occur when there is no
unbounded computation in the **written declaration**? Yes, **if
and only if Six fails**. In fact two fixed shapes suffice separately.
One starts with a single redex. In the other there are exactly two
redexes, and on a failure **either** first contraction loses every
R typing forever. No example of such loss is known.

Here Six means [C103](../research/claims/C103.md#the-equivalences)
at any fixed length bound. Assume e:e, (s,e,e) and (e,s,e) for all
s. No functionality is assumed. Use Ω⁺ to study the normal part
of the universal problem and ★ separately. This is a restriction
of the historical question. Six does not currently give the general
case. [C107](../research/claims/C107.md#the-typing-tests) already
answers the fixed-declaration question at the end of C106 for
normal subjects. [C108](../research/claims/C108.md) counts uses of
its predicate parameter. Here the final declaration contains **no
lambda**, and we count the actual contractions of a closed hidden
product, including its annotations. The construction uses two
separate functions to supply the same prefix.

### The fixed change

Use the following seven declarations Δ in order. Use U and V
only as abbreviations in their scopes.

    P:e, q:P→e, b:P, Q:e, v:Q→(q b)→e, f:Q, x:q b
    U = q b                     V = v f
    J₀ = ΠΔ.V x                 J₁ = ΠΔ.V ((λw:U.w) x)
    J(t) = ΠΔ.V (t U x)         K = Πt:H.ΠΔ.(V (t U x))→e .

Thus J₀, K and J(t) in t:H are normal, J₁ → J₀, and
J(i) → J₁. All four products have R sort e. The letters in
this section are local. Use L for seven closed normal arguments,
and h L for their successive application. The following test is
equivalent to Six.

> Whenever λd:e.h L e has any R type under h:J₁, it has some
> R type under h:J₀.

Indeed [C106's normal-form lemma](../formal/FrontierResearch/FixedPredicateFinal.lean#L18-L26)
applies under Six. We prove the other direction below.

### The two closed declarations

Write S₀ = J₀→J₀, S₁ = J₀→J₁, S(t) = J₀→J(t) and
a = λs:J₀.s. Take

    B(t,h) = Πs:J₀.Πk:K. k t L (λd:e.h s L e)
    W = (λh:S₁. e→B(i,h)) a
    Z = (λt:H.λh:S(t). e→B(t,h)) i a .

For either shape, quantify over **all** L as above for which
the selected declaration has R sort e in the empty context.
For each shape the first two questions are separately equivalent
to Six. There is also a third equivalent question for W.

* Does λd:e.y e have any R type under y declared at that term?
* Does **every** reduct of the declaration have R sort e?
* Does the declaration have **some single-step reduct** with
  **any** R typing? For this last question use W only.

For the last question the restriction to W matters. At Z the
first step is a head contraction at exact H. The resulting
application is R-typed by exact substitution and reusing the
last argument. Here are the complete graphs up to merging equal
nodes. Put W₊ and W₋ for W with S(i) and S₀ respectively in
place of S₁. Let B₀ replace a s by s in B(i,a).

    Z → W₊ → W → W₋
          ↘   ↓   ↙
         e → B(i,a)     (product)
              ↓
           e → B₀        (normal product)

Each of W₊, W and W₋ contracts at h to the very same first product.
Thus maximal paths from Z have lengths 3, 4 and 5. From W they
have lengths 2 and 3. The graph uses normality of **terms** in
L only. The application to s never substitutes one of these
arguments. An annotation can be erased before it finishes reducing.

Under Six, the final product has R sort e by ordinary subject
reduction and C103 at a closed normal judgment. Invert it and
remove its unused binder to get an R sorting of B₀. Reform B₀
at e using J₀:e and the mixed rule for its outer product. Under
s:J₀ replace s in the body by a s of exact type J₀. This sorts
B(i,a) at e. Likewise in any of the three h contexts replace s by
h s, lowering its assignment to J₀. The body is independent of
h before this substitution. Weakening and **exact** substitution
therefore give B(i,h):e in each of those contexts. Form the three
abstractions and apply to a using S(i) ↠ S₁ → S₀. This recovers
all the other nodes, with the starting typing of Z when needed.
The sorted return B(i,a) types the five-node lambda.

### Why the first product can force a loss

Assume Six fails. Use the [last argument](../formal/FrontierResearch/NormalLossThree.lean#L47-L65)
and [recasting](../formal/FrontierResearch/NormalLossRecast.lean#L31-L43)
of [C104](../research/claims/C104.md#two-adjacent-rounds-independent-of-telescope-length).
This time the supply need not consist of projections. In a normal
telescope Γ,x:A₀ with normal E and compatible closed normal
supply τ,c we have

    Γ ⊢R A₀:e          Γ,x:A₀ ⊢R E:e            E(τ,c) lost
    A₀(τ) ↠ A          E(τ,w) ↠ C(w)
    ⊢R A:e             w:A ⊢R C(w):r₀ .

The last sort r₀ is arbitrary. The actual c has an R assignment
convertible to A. Define the **seven closed normal terms** L by

    P = ΠΓ.e              q = λg:P.g τ           b = λΓ.A₀
    Q = ΠΓ.Πx:A₀.e        v = λg:Q.g τ           f = λΓ.λx:A₀.e→E
    x = c .

The notation applies to empty Γ too. The two occurrences of
g τ have different types. In the first, joining the assignments
at each domain gives g τ:e in R. In the second they give g τ:A₀(τ)→e.
Lower this last assignment to A→e **before** introducing v.
The product Q→A→e is R-sorted. We have not sorted A₀(τ).
Moreover q b ↠ A₀(τ) ↠ A. Thus the declared type of v after
the first three parameters is supplied up to conversion. The
remaining applications fit by the same argument. All formation
premises of P,b,Q,f come from the generic sortings and mixed
rules, and all argument joins preserve the instantiated return.

Here are the two computations on **assignments**. The second
must be a weak-head path all the way to the first product.

    v f (t (q b) c) ↠ e→C(t A c)
    v f c ↠wh f τ c ↠wh e→E(τ,c) .

In the first line t:H stays a variable. The first line also holds with I_A c in the
codomain if one starts at v f ((λw:q b.w) c), or at v f (i (q b) c).
Write I_A = λw:A.w. The second line uses the actual normal
lambda for f. It exposes **no product** before supplying the
last argument. It gives more than convertibility.

The recovered C(t A c) has R sort r₀ by exact substitution at A.
Only the input of t A:A→A is reduced to join the assignment of c.
The same holds for C(I_A c). Consequently

1. Under h:J₁ the test lambda has type e→C(I_A c).
2. Under t:H,h:S(t), the body h s L e can be given type C(t A c).
   Introduce the inner lambda. The input of k t L reduces to
   e→C(t A c), so we obtain B(t,h):e. The same proof gives
   B(i,h):e under h:S₁ using C(I_A c).
3. Form Z and W at e by introduction and application, with
   a:S₀ in R. W₊ also has this typing.

In contrast take h:J₀ in the first test. Every R assignment of
h L e reduces from E(τ,c) by [C106 tracking](../formal/FrontierResearch/FixedPredicateTrack.lean)
and the **second** computation. Indeed the successive assigned
codomains before the final e descend from the unreduced
instantiations, even when a product or its input was first
reduced. At the last e, factor any product assignment through
the weak-head product. No other sort choice changes the bound.
An introduction therefore sorts a reduct of E(τ,c). Drop the
unused d and h, contradicting loss. This proves the converse
for the fixed change.

In B(i,a), whether a s is retained or contracted, its assignment
descends from J₀. Apply the same argument to its call, then
remove the unused variables by Thin.drop. The surrounding
products and checker application force the inner lambda to be
typed. Neither B(i,a) nor B₀ has any R sort. In B(i,h) with
h:S₀ the same holds since h s also tracks J₀. Thus W₋ has
no R assignment either, by application and abstraction inversion.
All strict descendants of W in the graph have no R typing.
Since the first product on the weak-head path from Z or W is
e→B(i,a), both five-node tests fail as in §17.

The exact five-node subject does have ordinary type e→B(i,a)
by ordinary reduction of the declaration and product generation.
Each historical ending would require an R typing of that subject.
Alternatively every node of the graph has ordinary sort e.
At the untypable nodes either historical ending would require
R sort e. These are conditional failures, not instances found
by computation.

### The first identity can occur only in an annotation

In Z the first parameter t appears in S(t) and at k. To remove
the latter occurrence, use a second list L′ of seven closed
normal arguments and replace B(t,h) by

    B₂(h) = Πs:J₀.Πz:J₀. h s L′ (λd:e.h z L e) .

For the failure construction replace just f in L by
λΓ.λx:A₀.(e→E)→e to get L′. Now h s L′ accepts the inner
lambda at the same sorted assignment as before and returns e.
The preceding proofs of loss use the inner call at z. The
function h s L′ or its substituted instance cannot reduce to a
lambda, so inversion still reaches this argument at every reduct.

For the positive direction under Six, the two binders of B₂
allow **independent** exact substitutions s ↦ a s and z ↦ a z.
Thus the argument from the normal product covers partial reduction
of either identity, for arbitrary normal lists L′ and L meeting
the input typing. The same tests hold with both shapes, with
the single-step question again restricted to W. Each maximal
length increases by one. In Z there is now **only one t**, inside
the domain of the second abstraction. The first actual i has no second syntactic occurrence
in this version of Z. This is a case where the only way
the first parameter can matter is through a later declaration.

### Bounds and checks

With no redex a declaration exposing a first product is that
product itself. If its **only** redex is at the root, say
(λx:A.m) c, then A is normal. Any R input typing of the redex
gives c an assignment convertible to A, hence reducible to A.
Substitute exactly into the body typing obtained by inversion.
The root contractum keeps the input sort. In particular a
single root redex exposing a product immediately cannot produce
the failure of W. The single redex of Z is in function position.
The same lower bound does not imply preservation of a redex
*inside* an arbitrary context.

[boundary.py](../experiments/overnight-identity-r2/boundary.py)
checks empty, dependent and projection inputs. It follows every
one-step reduction of the written declarations, checks the path
lengths including the two orders of contracting the last pair,
and supplies positive R derivations at every node. It also tests
a different product output and a mixed formation rule. These
are successful instances. They cannot establish a failure or
exclude one. There is no bound here on reduction of v f c, the
size of the seven arguments, or sorting proofs stored at λd.

For the normal part the next question concerns the application
**q b inside the assignment**. It is formed by two normal terms
and need not have a normal form after application. Can the sort
of C(I_A c) be transferred to some reduct of E(τ,c) using the
fact that the two normal functions q and v supply exactly the
same list? A proof would settle Six. The nonnormalizing part of
§17 would still need a separate argument.

## 19. Keeping an earlier argument fixed through later declarations

In §18 the two functions q and v feed identical actuals to
different programs. Does that permit contraction inside a stored
type even when the annotation of the call still reduces?
The following sufficient condition looks at the **argument**
and permits changes both in the subject and in later declarations.
It also explains why an argument bound inside the moving declaration
is a different case.

### The condition and conclusion

Fix any PTS and an R-valid prefix Γ. Use fresh names. Select a call

    (λx:A.b) a

at any depth in syntax over Γ and later variables. Require A and
a to use only Γ as free variables and require

    for every a ↠ c,    Γ ⊢R c:A .                              (1)

There is no restriction on b. For instance (1) holds for a normal
argument at its exact type or an earlier variable at a reduct
of its declaration. There is **no stability condition on A**.
All subsequent substitutions in this section leave Γ fixed.

Write m ⇒ n for a simultaneous operation. Keep variables and
sorts. Proceed through both children of any constructor, including
both binders. At a selected call one may instead take

    (λx:A.b) a ⇒ b′[a/x]        if b ⇒ b′ and (1) holds.

In this last clause do not also operate in A or a. This is a
reflexive subrelation of beta reduction. Paths consist of finitely
many such operations. They can erase a selected redex inside any
term, including below a lambda or in a dependent type.

**Transfer.** Suppose Γ,Δ ⊢R m:T and apply the operation pointwise
to Δ, giving Δ′, and to m, giving n. Then Γ,Δ′ is R-valid and
Γ,Δ′ ⊢R n:U for some T ⇒ U. The same holds for paths. In particular
each sort is kept exactly. Moreover for any competing m ↠ z there
are n ↠ w and z ⇒ w, with a path on the right if we began with
a path on the left. The competing steps require no R typings.

### Proof

The following argument is related to
[C074](../research/claims/C074.md#proof) and
[C075](../research/claims/C075.md#proof).
Here the fixed prefix controls which arguments are still available
when a redex is copied.

**Substitution.** Given m ⇒ n, replace each later variable by
a pair of expressions related by ⇒ in another extension of Γ.
The resulting terms are still related. Induct on the operation,
adding the fresh bound variable on both sides under each binder.
At a selected root neither A nor a changes on either side. This
also proves the required renaming and weakening statements.

**Projection.** First compete with one arbitrary contraction.
For two structural moves descend to that position. If the
competing step contracts an application that the operation
passes through, it still has a lambda on the left after the
operation. Contract there and use substitution for the operation
on the competing contractum. If the operation selects the root
and the raw step also takes it, use substitution on the body with
a unchanged. If the raw step is in b, project there and substitute
a. If it is in A or a, say the surviving pair is A′,a′, the
new root still qualifies. Every reduct of a′ has assignment A,
which lowers to A′. Erase that root, using the same operation
on b. On the other side reduce every inserted copy of a to a′.
This covers erasure as well as duplication. Iterate over the
raw steps, then over the operations to obtain the path version.

**Typing.** Use an R presentation with lookup in a valid context,
axioms there, and both formation premises explicit at introduction.
It follows by weakening and product inversion. Conversely, form
the product before each abstraction. One may eliminate explicit
weakening in the former presentation by renaming a proof through
a lookup-preserving inclusion into a valid context. The induction
extends the inclusion at the fresh variable. Trailing assignment
reductions commute with renaming.

First assume the two contexts valid. Induct on this presentation
of the R proof with a given operation on the subject and declarations.

* A lookup gets the corresponding changed declaration, or keeps
  the earlier one. Axioms are unchanged. A trailing reduction
  of an assignment uses projection, then R reduction to the join.
* At a product obtain the domain sorting, extend both contexts
  and obtain the codomain sorting. At a lambda do the same for
  the domain and use the body induction to get B ⇒ B′ on the
  introduction return. Apply the induction on the **separate**
  sorting of B to precisely that operation. Reuse its sort and
  the same product rule. No change of a chosen sort is needed.
* In a structural application the assigned product has changed
  from Πx:A.B to Πx:A′.B′ with the components related, because
  no operation contracts a product at its root. Join A′ with
  the changed argument assignment, both below A. Lower only
  the input of the product, retaining B′. Substitution proves
  the operation on the instantiated return.
* For a selected application, apply the function induction to
  λx:A.b ⇒ λx:A.b′. Write Πx:L′.V′ for the resulting assigned
  product. Generation supplies b′ at a type reducing to V′
  under x:A. Weaken (1) into the target context and substitute
  a:A **exactly**. This gives b′[a/x] at V′[a/x]. It is the
  required operation on the previous assignment by substitution.

Finally validate Δ′ in order, using the proved implication on each
old declaration sorting with just the prefix validated so far.
This also gives all intermediate validities for paths.

**Narrow Lean check.** The critical question was whether a retained
call at an independently reduced annotation and argument could
keep its *exact existing assignment*. With (1), if the call
reduces to n and Γ ⊢R n:T, one can take n ↠ d with b[a/x] ↠ d
and Γ ⊢R d:T. The temporary stdin proof used
[Root.fromApp and fromLam](../formal/FrontierResearch/Root.lean#L23-L49).
If the root has gone, take n. Otherwise use
[Pair.appInv](../formal/FrontierResearch/Pair.lean#L33-L40),
[Repair.generation](../formal/FrontierResearch/Repair.lean#L64-L76)
and product inversion. For the residual annotation A′ and argument
c, lower c:A to A′ and use
[exact substitution](../formal/FrontierResearch/Regular.lean#L91-L97).
Reduce the resulting assignment to T. Lean 4.33.1 accepted
`retainedCall` with `propext` and `Quot.sound` using the same
[earlier imports](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3)
as §14. Only this local calculation was tested in Lean.

### Applying it to the shorter product

In the notation of §18 take **any** A,C in the shorter product
reply. Work over the empty prefix. Suppose A₀(τ) can reach a term
T by the above paths with ⊢R c:T. This suffices even though A and
T may have been found by independent reductions. Project against
A₀(τ) ↠ A to get A related by a path to A′ with T ↠ A′.
Change the declaration in w:A ⊢R C(w):r₀ to w:A′. Then
substitute c:A′. This gives **C(c):r₀ itself** and answers the
hidden return because E(τ,c) ↠ C(c). The proof also works in
a fixed R-valid prefix. One may interleave [C075](../research/claims/C075.md)
walks at level zero on that one domain. Each has projection and
transports a sorting under the changed last declaration.

The calls q b and v f always qualify directly for (1), but their
contracta still apply the whole list. For a loss, **every** route
from A₀(τ) to **every** assignment of c must go outside these
permitted operations. There is always a raw route to some
assignment, by joining the convertible types and lowering the
assignment. Equality of the two lists alone has not supplied a
permitted route.

### A closed example outside the domain test

In ★, or with e:e and the mixed rules, let

    Δ = X:e, f:X→e, x:X
    D = ΠΔ.e                 r = λΔ.f x
    G = Πz:D.z X f x
    T(t) = ΠΔ.Πg:G.t X f x
    a = λΔ.λg:G.g r
    K = Πz:D.T(z)→e          L(k) = Πz:D.Πy:T(z).k z y
    P(t,u) = Πk:K.Πg:L(k).k t u
    F = λt:D.λu:T(t).P(t,u)
    c = λk:K.λg:L(k).g r a .

All displayed terms at variable t,u are normal. The normal
a has R type T(r) **without reducing r X f x**. Its body has
this assignment by the application at g and the sorting comes
from r:D. Likewise c has normal R type P(r,a). In the one-entry
prefix w:Πt:D.T(t)→e, use A₀ = w r a and τ = F. Then

    A₀(τ) = F r a → (λu:T(r).P(r,u)) a → P(r,a) .

Both steps satisfy (1) with empty prefix. The second annotation
T(r) is nonnormal. This answers the domain test just proved
even if the shorter product has already reduced inside T(r).

For comparison, no [C075 walk](../research/claims/C075.md#paths-with-earlier-variables)
at level zero takes A₀(τ) to an assignment of c. By generation
at the two lambdas and the neutral g r a, every assignment of c
reduces from P(r,a), which is normal. Before the first root
activation, the parts F,r,a are normal. No path can go to a
variable-free sort/product tree since the unique normal form
contains k r a. Once r is supplied the second call must retain
u in order to return it as the last argument of the neutral k.
Skipping cannot replace u by a tree, since its image a is a
normal lambda. Nor can any enclosing part of this use reduce to
a tree. Retention requires a stable reduct of T(r) reached by
the allowed operations.

The only raw changes in T(r) are under the four binders of
Δ,g:G. There the first step at r X has domain e. The next is

    (λf:X→e.λx:X.f x) f .

Even if both steps are considered in one operation, the latter
call cannot skip its parameter. The body uses it as the head
of f x, with its image a variable and no surrounding tree option.
The domain X→e is normal but unstable at that level. The binder X
is among the four variables open to arbitrary substitution there.
Substituting a term with a redex for X witnesses instability.
So a C075 walk cannot erase this second redex. A stable term
cannot retain it either. This uses the same level distinction
as the [earlier control](../formal/FrontierResearch/PrefixControl.lean#L10-L32).
It is a separation from that particular sufficient test, not an
exclusion of other methods.

[anchors.py](../experiments/overnight-identity-r2/anchors.py)
checks the exact typings, all four raw states of T(r), all six
states of A₀(τ), and an open example where the earlier variable
stays fixed under another binder. The nonexistence argument for
the C075 walk is by the rules above, not by this enumeration.

### Why the prefix restriction matters

At the single redex of J₁ in §18 the argument x is a variable
at precisely q b in the local context. But x is bound **inside**
the declaration that we want to move. Supplying the seven terms
replaces x by c, which is precisely where (1) can fail. Permitting
all such variable steps through product binders would settle
Six by §18. With the same relaxation at the redex of J′ in
[C106](../research/claims/C106.md), transfer under a changed
declaration would settle historical EP itself, even though the
argument occurs just once as a bare argument to F. Thus the
new path test helps with the independent earlier variables in
§7, and cannot be applied to that open step by treating a
later supplied binder as fixed.

## 20. Checking the actual uses of a bound identity

The obstacle in §19 is universal quantification over later arguments.
Instead inspect the **old R proof**, including its return sortings.
For the fixed change J′ to J of §7 this works even under binders
that will receive arguments without their written types. Only certain
applications on paths from lambda bodies need an extra comparison.
The proof gives a sufficient test in any PTS and a necessary obstruction
for historical failure. One failed comparison alone is inconclusive.

### The operation

Use E locally for an operation, separate from the expression in §18.
Let ↘ delete any number of identity calls and calls with an unused
parameter, also inside annotations. These are exactly the compatible
steps generated by

    (λx:A.x) a ↘ a             (λx:A.b) a ↘ b    if x is absent in b.

Include zero steps. Write E m for the result of first erasing both
children recursively, then making either deletion if available at
the root. This is a finite traversal. At a deleting root the answer
is an already processed child or lambda body. Use fresh names.

* A deletion strictly decreases size. Both sides of a generating
  step have the same E, including inside another term. In particular
  m ↘ n implies n ↘ E m. A product retains its two children up to ↘.
* Deletions survive substitution. In particular E(b[a/x]) is
  E((E b)[E a/x]). The outer E matters when substitution creates
  another deletion.
* **Monotonicity.** If m ↠ n by ordinary beta reduction then
  E m ↠ E n. At a root step use the preceding equation. If E b
  is x or omits x, erasing the redex already gives the answer.
  Otherwise contract the root of (λx:E A.E b) (E a) and finish
  deleting. For a structural step in an application, use induction
  on its children. An erased operator which is an identity stays
  an identity on reduction. One with an unused parameter still
  ignores that parameter. In the latter case the old body reduces
  to the new one. If there was no deletion initially, simply
  reduce both children and perform any new deletion. The remaining
  constructors are structural. Iterate.

Use the path P of [C074](../research/claims/C074.md) as in §10.
Equality also works for P. We use closure under substitution and
constructors, projection on both fields of a product, preservation
of R sorts and the following direction of projection.

    X P Y,   X ↠ L    imply    L P Z,   Y ↠ Z    for some Z.

### The test on an R proof

Use the presentation of §19. Start with a weak request. A strong
request also controls the assignment. At a literal sort as assignment
one can always use a weak request. Axioms and lookups pass. A closed
normal subject can stop immediately. It and its R assignment are
closed by §3, and strengthening then weakening copies the proof.
Use these instructions on the remaining inferences.

* Preserve the request through assignment reduction. At a product
  request both sortings weakly. At a lambda request both sortings
  weakly and its **body strongly**. The second sorting concerns
  the actual return used for introduction.
* At an application f a with premises f:Πx:A.B and a:A put T=B[a/x].
  For a weak request inspect both premises weakly. For a strong
  request inspect the function strongly. Inspect the argument weakly
  unless E f is a literal identity λz:L.z.
* In that last case inspect the argument **strongly** too and supply
  one term U with

      E A ↠ U,             E T P U .                             (2)

  A forward path on the left matters. Convertibility does not suffice.

The extra premise thus concerns only calls reached from a strong
request. It includes identities exposed by previous deletions.
One may supply explicit finite paths for (2). No decision procedure
for their existence is asserted.

**Transfer.** Suppose Γ ⊢R m:T passes. Map Γ into an R-valid Δ by
σ. For each variable x:C require an R typing of σx at some V with

    (E C)σ P V .

Then for **every** m ↘ n we have Δ ⊢R nσ:Y with Tσ ↠ Y. For a
strong request we have (E T)σ P Y. In particular the chosen sort is
preserved. The subject can stay unchanged or undergo any of the
deletions. E acts **before** σ. We do not erase newly activated
calls in nσ by this assertion.

For example, changing h:J′ to h:J and even h:D to h:D₀ in §13
meets the image hypothesis by lookup. Later unchanged declarations
can be reduced as assignments to their E images. If they need
validation, apply the test to their old sortings in order. In §18,
if (E (A₀τ)) P U and c:U in R, project against E (A₀τ) ↠ E A.
This yields (E A) P V with c:V in R. A passing proof of C(w):r₀
under w:A now gives **C(c):r₀ itself**. No condition on all
reducts of c is needed. The check on the proof of C remains.

### Proof of transfer

Induct on the R proof for all such maps and all partial deletions.
A strong conclusion implies the weak one since T ↘ E T. A weak
answer at a literal sort is already strong. The variable assumption
and axioms give the base cases. At a final assignment reduction,
use an ordinary join for a weak request. For a strong one apply
monotonicity before σ, then use projection of P across that raw path
after σ. Lower the assignment to the join.

At either binder recover the actual domain sorting at A′σ, where
A ↘ A′ is the given partial deletion on the domain. Extend by the
new variable there. It can take (E A)σ, since A′ ↘ E A. Products
now follow with both original sorts. At a lambda the body has an
assignment Y with (E B)σ P Y. Apply the other sorting induction
**at the full deletion of B**. It supplies (E B)σ:q at exactly
the old sort. Hence Y:q by P. Introduce and lower only the assigned
domain from A′σ to (E A)σ. This gives even the strong conclusion.

For an application there are three possibilities. Suppress σ
where unambiguous, with x fresh.

1. **Retain the root.** Join the argument assignment with the new
   product domain, leaving the new codomain C alone. The weak
   conclusion follows by instantiation. For a strong answer we
   have (E B)σ P C. Lower the instantiated return by finishing the
   deletions of the argument. We are now at C[(E a)σ/x]. We have

       ((E B)[E a/x])σ P C[(E a)σ/x],
       ((E B)[E a/x])σ ↠ (E T)σ .

   Project and lower the assigned type. There is no demand for a
   strong argument on this route.
2. **Delete an identity.** The operator has a deletion to λx:L.x,
   so E f is an identity. The answer n is a partial deletion of a.
   For a weak request A and T are convertible. Indeed ordinary
   reduction types the identity at Πx:A.B, so generation and
   product injectivity compare both components with L. Join the
   weak argument assignment with Tσ.
   For a strong request the argument has type V with (E A)σ P V.
   Apply (2) after σ. Project against (E A)σ ↠ Uσ. This gives
   Uσ P Z with V ↠ Z. Thus (E T)σ P Z as required.
3. **Delete an unused parameter.** The operator has a deletion
   to λx:L.n with x absent in n, allowing the remaining deletions
   inside that body. Apply the function induction there. Its
   product assignment has a codomain C below Bσ, with (E B)σ P C
   in the strong case. Generation and assignment reduction type
   nσ at C under x:Lσ. By §3 the assignment also omits x. Drop
   that declaration by [strengthening](../formal/FrontierResearch/Thin.lean#L118-L133).
   In the weak case substitute aσ in the path to C. In the strong
   case repeat the projection in case 1. The endpoint C is
   independent of the argument.

This proof permits new deletions after arbitrarily many earlier
ones. It never inducts on the proof of a beta reduct. Contrast the
specific marking at a literal sort in [C086](../research/claims/C086.md)
and the development of all visible calls in
[C007](../research/claims/C007.md).

**Narrow Lean check.** In case 2, if the erased return already has
sort q, does the meet in (2) give an assignment of the new operand
at that same sort? With the [imports used in §19](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3),
Lean 4.33.1 accepted the stdin check `erasedReturn` using
[Chain.project and Chain.sorting](../formal/FrontierResearch/DelayedTreeChain.lean#L33-L48).
From a:V, A P V, A ↠ U, T P U and T:q it gives Z with T P Z,
a:Z and Z:q. The axiom report was `propext`, `Quot.sound`.
Only that implication was checked.


### Where only one comparison can carry the whole problem

Assume failure in Ω⁺ or in ★ and take the corresponding V,W,M,N
of §13. Keep y:W,k:(e→M)→e. In the notation of §14 use just h:J′
and change it to h:J. Put

    b(z) = k (λd:e.z e)       F = λz:V.e→b(z)
    m = λd:e.h V F y e        Iᵥ = λz:V.z .

The old return of this lambda is b(Iᵥ y). The proof is the one
in §14 without s. Under h:J every reduct of m is untypable in R
by the same tracking argument. On the written path h V F y e
there is **no** identity to delete. In the return sorting, the
head of the body under k is Iᵥ y applied to e. The old proof can
take Iᵥ y:V using the argument assignment W. Its single comparison
asks for

    E W ↠ U,             E V P U .                              (3)

All other parts can pass. The calls headed by a variable stay so
under E. The subproofs for the closed normal operands of §13 can
stop, including the projections with possibly expensive sortings.
In V the outer lambdas return a product after all the arguments.
The dispatch lambda has body headed by its parameter with three
arguments. Neither is an identity under E. The open list consumer
returns e. In the finished case the extra identity inside the
sorting of J′ occurs in an argument of F in that declaration, with
a weak request and exact input X anyway. The body of Iᵥ is a
variable. In particular the proof of W's validity is separate from
the test, since both contexts are already R-valid.

**Even changing the assignment of y cannot solve (3).** Every
such assignment reduces from W. Also E V ↠ e→M by monotonicity,
since E M = M. Here g and i in M=g i are normal and g is neither
an identity nor a constant. If E V P U for any U below W, project
against this product. Then U ↠ e→M′ with M P M′. Thus M′ has R
sort e. By head factorization at W this would sort a reduct of N,
contrary to §13. This argument works also for the E image of any
assignment of y in place of E W. Hence conditional on failure,
**one site suffices and zero cannot suffice** in this test.
The input with two earlier variables is intentional. A failure in
the one-variable test of C106 must also defeat the comparison in
every proof, without this upper bound on the number of sites.

### Controls and limit

Write L₀=X and Lⱼ₊₁=Lⱼ→Lⱼ. In J replace x in F x by

    Id(Lₙ₋₁) Id(Lₙ₋₂) … Id(X) x              (n ≥ 1)

to get Jₙ, with Id(D)=λz:D.z. Then J₁=J′. The chain takes exactly
n successive contractions, each exposing the next. Put

    V = (λ_:e.e→Jₙ) e           W = (λ_:e.e→J) e
    b(z) = Πk:(e→Jₙ)→e.k (λd:e.z e) .

Use F and m as above in y:W,h:J′. Both W and V hide a product.
No assignment of y is V, since the only reducts of W are W and
e→J. The erased domains coincide at e→J. Thus (3) passes even
with P equality. Indeed the new stored return b(y) is R-sorted,
using J at y e and decreasing the input of k. The deletions inside
Jₙ use a variable bound inside the changed type and need not satisfy
§19. This argument has no bound on n.

The check can be stronger than necessary. Take y:e→e and
V=(λX:e.X→e) e. For Iᵥ y:V the assignment e→e cannot reach
E V=V. Equality for P would reject this comparison. C074 does
give the path from V to e→e, since the annotation e is closed
normal. And λd:e.(Iᵥ y) e has a body at the literal sort e, so
the test does not even request the comparison there. Both this
lambda and λd:e.y e are R-typable.

[erase.py](../experiments/overnight-identity-r2/erase.py) checks
the hidden products for n from 1 to 6 using each of two sort
choices, and the direction control. It checks E against ordinary
one-step reductions on 20 small raw terms with 19 edges, including
duplication, a newly unused parameter, and use only in an
annotation. These are controls, not an enumeration of R proofs.

**Remaining question.** At (3) a possible repair may choose a
return of y e instead of repairing the assignment of y. The
problem is the sorting of that exposed return. Nothing here
assumes that an R-sorted application has an R-sorted first
product. The printed rule and its [counterexample](../research/claims/C001.md)
are unaffected.

## 21. Why a uniform path out of the operator is too much to ask

Here is a **positive** instance of §20. Even matching the returns
*after* the call on e by the same kind of path would require a
global result. This is an obstruction to the method. It says
nothing negative about the typing.

Work with e:e and the mixed rules as in §18. Put

    L = ΠX:e.ΠF:X→e.Πx:X.(λz:X.F z) x
    J = ΠX:e.ΠF:X→e.Πx:X.F x
    V = (λ_:e.e→L) e           W = (λ_:e.e→J) e .

In y:W the two lambdas

    λd:e.((λz:V.z) y) e        λd:e.y e

have R assignments e→L and e→J respectively. Indeed L and J have
R sort e by direct formation. Use V ↠ W at the first identity's
input and keep V at its output. Both assignments can be reduced
to e→J. There is no hidden failure.

Suppose P is any raw subrelation of beta reduction satisfying the
[C011 hypotheses](../research/claims/C011.md), with component
projection on products as in §20. Suppose also that P preserves
R sorts. A path matching the operator as in (3), **or** matching
the displayed old return L to any assignment of y e by the
corresponding comparison, implies historical EP in the test
settings.

In fact E V = e→L. Every assignment of y erases to e→J, which
is normal. Every assignment of y e is J by product factorization.
Both L and J are fixed by E. Thus either match gives L P J,
possibly after peeling a product. Peel three more products to get

    (λz:X.F z) x  P  F x .

This is exactly the open probe of C011, with three distinct
variables. It forces cofinality on **all raw reductions**. In
particular every reduct of an R-sorted term would have a further
reduct at the same R sort. Applied to the hidden W of §13 at
its first product, this contradicts any failure in Ω⁺ or in ★.
Conversely if the corresponding EP holds in that table, full beta
reduction preserves R sorts and meets these comparisons.

For a test without product projection one can leave X,F,x free in
the context with the displayed declarations and use just the two
innermost expressions as L,J. Matching the returns then gives the
same probe directly. The argument uses the **raw** substitution
law of C011. It does not exclude a test restricted to the actual
typed calls. Section 22 gives a separate restriction on such tests.

## 22. A hidden product reached with only lower arguments

There is a limit even to a successful analysis of **every prefix**
of the actual application. Use the original lower and upper classes
of [C033](../research/claims/C033.md), denoted L and U in §1.
Lower is the stronger test. A lower function must handle lists of
upper inputs. An upper function need only handle lower inputs.
Handling asks for an R answer below each reduct at a reduct of the
assignment. It does not require that assignment to be R-sorted.

**Result.** In Ω⁺ for the universal historical question, and in ★
for that question in ★, it suffices to test the two fixed subjects

    λd:e.h r⁺ e          λd:e.h r e

under a single closed R-sorted declaration of h. The first reduces
to the second by its only beta step. The second is normal. The
operator h, both closed arguments r⁺ and r, the argument e, and
both nonempty application prefixes in each body are **all lower**.
Both bodies share an R assignment and both shorter prefixes
even share an R-sorted assignment. Nevertheless requiring
any R typing of the second lambda on the inputs below is equivalent
to the full historical question. No bad input is known.

Compare [C107](../research/claims/C107.md) and the
[single-declaration test in the Route B draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/5f18f8258853f017c37050d8ff03d2b901fdfe4a/notes/2026-12-15-testing-the-first-supply.md#a-second-fixed-test-using-only-one-declaration).
The latter already uses this outer syntax with different inputs.
The earlier operator returns F x for a supplied predicate and
a supplied value. Here the only calls made on a supplied function take a fresh
variable and a literal sort. This makes **both** inputs lower, without
assuming EP or any solution of the identity test.

### Fixed inputs

Use e:e and (s,e,e),(e,s,e) for every s. Write I(T)=λz:T.z.
In A:e,T:e,f:A→e→T put

    K (A,T,f) = Πk:(A→T)→e.k (λx:A.(f x) e)
    K⁺(A,T,f) = Πk:(A→T)→e.k (λx:A.I(T) ((f x) e))
    Q = ΠA:e.ΠT:e.(A→e→T)→e
    r  = λA:e.λT:e.λf:A→e→T. e→K (A,T,f)
    r⁺ = λA:e.λT:e.λf:A→e→T. e→K⁺(A,T,f) .

Both have the **same normal type Q** in R. In the generic context
(f x) e has exactly type T. In either version form A→T and use k.
The sole step r⁺ → r is at that exact input. The letter K here
is a local abbreviation, unrelated to the terminal type of §17.

**Why both are lower.** Work after any allowed renaming into an
R-valid context. By the ordinary typings we may compare assignments
up to conversion in the argument tests. Handling is invariant under
conversion by confluence and assignment reduction. It suffices to
test r. No list has more than three entries, since the return is e.

With no inputs use the closed normal R typing. With just the first
one or two, the supplied types have the upper property at e. They
therefore have a further R sorting at e after any reduction. Contract
the initial calls. In the remaining lambda, the supplied terms occur
only as type parameters, never as operators. All reductions are in
their copies. Join the finitely many copies of each parameter and
take a further R-sorted term at e. At these common choices repeat the
generic introduction. The resulting assignment is a reduct of the
specialized product, which suffices by handling up to conversion.

With all three inputs write them A,T,f again. It suffices to handle
e→K(A,T,f) at e. Take any reduct. It still has the two products,
the k application and the lambda at x. Join the copies of A in the
two domains and choose a further A′:e in R. In the extension x:A′,
the variable x is lower at A by lookup and ordinary conversion.
The literal e is lower at e. Hence the upper input f at A→e→T
handles **f x e at T** there. Use its reply below the present
body reduct. This gives n:B in R with T ↠ B. We can work without
k because neither the original body nor any reduct mentions it.

Join B with the copy of T in the domain of k. Choose a further
T′:e in R by the upper test at T. All these type paths are in
the earlier context. In particular a reduction of the weakening
of T cannot introduce x, and dropping the extra name gives a
path on T itself. Lower n's assignment to T′. Now introduce
λx:A′.n at A′→T′. Weaken past k:(A′→T′)→e, apply k and form
both products, also weakening past the unused binder of e→.
This is a further reduct at e. Thus r is lower, and so is r⁺.
The argument uses no functionality, normalization or R subject
reduction. In particular it does not infer that f accepts arbitrary
upper arguments.

### The one declaration and the pointwise answer

Let W,M,N be closed. Assume precisely

    ⊢R W:e             ⊢R M:e
    W ⇀* e→N           M ↠ N ,

where ⇀* stops at the first product. Put

    a = I(W)           Dₕ = Πw:Q.w W M a
    Y = r W M a        Y⁺ = r⁺ W M a
    Z = K(W,M,a)       Z⁺ = K⁺(W,M,a) .

Then Dₕ,Y,Y⁺ have R sort e. In each case a:W→W and the required
input W→e→M meet at W→e→N. The last step is an application
after lowering just the needed assignments. No R sorting of N
has been used. The first products of Y and Y⁺ are e→Z and e→Z⁺,
respectively, after exactly three head contractions.

In h:Dₕ we have these *common* assignments in R.

| Subjects | Assignment | Reason |
| --- | --- | --- |
| r⁺, r | Q | The introductions above |
| h r⁺, h r | Y | Lower Y⁺ to Y |
| h r⁺ e, h r e | Z | Expose each first product and lower Z⁺ to Z |

All are also lower at the displayed types. Indeed h is lower by
neutrality. Apply the lower-head rule of §1 using the proved inputs
and e. For legality the last assignment has an ordinary sorting
at e by ordinary reduction from Z⁺:e, proved next. Taking Z as
assignment does not presume that Z has an R sort.

**Old introduction.** Work under x:W. The term (a x) e has
assignment N by exposing W. Reduce the input alone of I(M):M→M
to N. Hence I(M) ((a x) e) has type M in R. Abstract at W→M,
use k and form Z⁺:e. Thus λd:e.h r⁺ e has R assignment e→Z⁺
and also e→Z by reduction.

**New introduction.** The following are equivalent on each input.

1. Some reduct of N has an R sort.
2. Z has R sort e.
3. λd:e.h r e has R assignment e→Z.
4. λd:e.h r e has any R assignment.

For 1 ⇒ 2 take N ↠ N′ with N′:s in R. Lower the assignment of
(a x) e to N′. Use (e,s,e) for W→N′ and reduce the input of k
from W→M to W→N′. This gives the literal sorting Z:e. The table
of common assignments gives 2 ⇒ 3, and 3 ⇒ 4 is immediate.

For 4 ⇒ 1 invert the introduction, including its product proof.
Every assignment of h r reduces from Y by lookup and application
inversion. By [first-product factorization](../research/claims/C068.md#which-product-is-relevant)
every assignment of h r e reduces from Z. Thus some reduct of Z
is R-sorted. The product and the application headed by k survive.
Their inversions require an R typing of a reduct of

    λx:W.((λz:W.z) x) e .

The two copies of W may reduce **independently**. If the inner
identity fires, x has only assignments below W. If it remains,
inversion of the identity forces every assignment of its call
to reduce from W too. Neither x nor the identity applied to x can reduce to a lambda.
Applying to e therefore gives only assignments below N. The inner
introduction forces an R sort on one such assignment. It reduces
from the closed N. Drop the extra declarations by strengthening.
This proves 1.

### Scope, evidence and next question

Take Ω⁺ for universal historical EP and separately ★ for EP in ★.
On a failure, §13 supplies M,W,N with 1 false. Alternatively in
[C106](../research/claims/C106.md) take the lost b(a) there and
use its declaration D and actual a to form

    M = (λh:D.b(h)) a       W = (λh:D.e→b(h)) a       N = b(a).

In this display only, D,a refer to C106. Both head computations
use a single root step and both inputs have R sort e by lowering
the domain. Thus even this subclass suffices.

Conversely the old lambda is ordinarily typed and reduces to the
new one in the very same context, including its binder annotations.
Ordinary subject reduction gives the new lambda at e→Z. Both
historical endings require an R typing of it, so EP implies 4.
At the closed ordinary sorting Z:e either ending would require
Z:e exactly in R, since e is irreducible. This proves the claimed
equivalence, independently of the [printed replacement](../research/claims/C001.md).

**Narrow Lean check.** Does the last inner call still track N when
its lookup declaration has already changed? Lean 4.33.1 accepted
`fixedCall` on stdin with `propext` and `Quot.sound`, using the
[existing imports](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3)
Root, Pair and TwinStream. For any lookup x:U, W ↠ U, first
product A→N of W, any argument v, reduct n of (I(W) x) v
and R typing n:T, it concludes N ↠ T. It uses
[application and variable inversion](../formal/FrontierResearch/Pair.lean#L17-L40)
and [head factorization](../formal/FrontierResearch/TwinStream.lean#L41-L49).
Only this implication was checked. The surrounding proof, including
lower membership, is informal.

[lower.py](../experiments/overnight-identity-r2/lower.py) checks
the positive instance of §21, the two observer terms, their
single step and normal endpoint, and three positive instances
of this construction. It replays both possible formation outputs
on Z, verifies the three head steps and checks one assignment
for each of 32 combinations of lookup and call reducts. It does
not decide lower membership or absence of an R typing.

**Where the missing information sits.** On a failure all inputs
to h in the written calls are lower, but the arguments **inside
its declaration** are different. M cannot handle e, since it
reaches N. W cannot handle e, since sorting a reduct of e→N
would also sort a reduct of N. Even I(W) cannot handle its own
type. Request the reduct I(e→N) and invert any further introduction.
And Dₕ cannot be cofinally sorted. Reduce just the indicated M to
N inside w W M a. The normal declaration Q of w forces the second
operand at e in any R-sorted reduct. This would give a reduct of
N at e after strengthening. These are tests in the original C033
contexts. They do not put this context in the more restrictive
[closed-world class](2026-12-14-closed-world.md).

So lower membership of the whole spine omits the needed
regularity of its **assignment**. A sharper question is whether
one can still force the loss with a cofinally sorted declaration
of the receiver. The current Dₕ cannot do so. A proof using only
the strength of the external operands would already have to solve
the hidden-product problem here.

## 23. When the declaration can always recover

The last objection in §22 concerns the declaration itself. In the
construction below it can recover **exactly** when the underlying
term and context can recover together. The new question is whether one can
recover a *sorted assignment* as well. It arises even for a fixed
lower input that just places its two parameters into a product.
Each parameter occurs once in the product, outside operator position.

Use e and the mixed rules of §22. This argument permits terms
without normal forms. Section 24 states separately what it gives
for normal data, arbitrary data and the unresolved middle case.

### The input and the two questions

Take an R-valid telescope Γ and three normal terms B,q,b there
with

    B:e       q:B→e       b:B       M = q b .

Require these three R typings also in each R-valid pointwise reduct
of Γ. Closed normal choices suffice for the examples and for both
reductions to known problems below. Let m have an R assignment
convertible to M in Γ. In particular m:M in D. Neither m nor M
need be normal. We ask two different questions.

* **Joint recovery.** For every separate reduction of Γ and of m
  can we reduce both further to an R-valid Γ′ and n with an R
  assignment convertible to M in Γ′?
* **Sorted assignment.** Is there some m ↠ n with, in **Γ**,

      n:U      U:s      in R,       U ≡ M                         (4)

  for some U and some sort s?

An assignment convertible to M can always be lowered to one below M.
In (4) keep the sorted representative itself. Lowering it need not
preserve its sorting. Any R typing in a valid reduced telescope
lifts back to Γ by exact substitution. Original variables take
their reduced declarations by assignment reduction.

### A fixed lower input

Use the [C103 test](../research/claims/C103.md) on a term m, also
used in [PrincipalSupplyTag](../formal/FrontierResearch/PrincipalSupplyTag.lean).
Write

    K(T,n) = Πu:(e→T)→e.u (λc:e.n)
    V = ΠT:e.T→e
    v = λT:e.λn:T.K(T,n) .

For arbitrary m, (4) is equivalent to **some reduct of K(M,m)
having any R typing**. Given (4), use n in the body. Introduce
at e→U using (e,s,e), and join the input assignment of u to this
product. This gives K(M,n):e. Conversely the two binders and the
application headed by u survive. Inversion requires a typing of
λc:e.n for some m ↠ n at a reduct of e→M. Its actual introduction
return has an R sort and converts to M by product inversion.
Strengthen away u and substitute e for c. No normality of m or M
is used. The same argument works when their copies have already
reduced independently.

**Why v is lower.** It has the closed normal R typing v:V.
With the first upper input T:e, recover each reduced copy at a
common further T′:e and repeat the introduction at T′→e. With
both upper inputs T and n:T, consider any reduct of K(T,n).
The only changes are to T and n. Below the current copy of n obtain
an R assignment reducing from T. Join this assignment with the
current copy of T and use the first input again for a further
R-sorted T′:e. Introduce at e→T′ and form the product. There
can be no more inputs. This proves the original C033 lower test
after all allowed maps. The same proof with an extra outer e→
works for

    w = λT:e.λn:T.e→K(T,n) .

Write K⁺ and w⁺ for the versions replacing n in the body of λc
by (λa:T.a) n. This gives one exact contraction w⁺ → w, so
w⁺ is lower too.

### What one use of v can expose

Use the following **fixed normal** telescope Δ and types. Capital
B and the other names in Δ are bound afresh. The unbound B,q,b,m
in an actual list below still refer to the input in Γ.

    Δ = B:e, q:B→e, b:B, n:q b
    Y(z) = ΠΔ. e → z (q b) n
    Y₀   = ΠΔ. e → K(q b,n)
    J    = Πz:V.ΠΔ. (e → z (q b) n) → e
    P    = Πz:V. Y(z) → e
    X    = Πt:V.ΠΔ. t (q b) n .

Here Y(z) is normal for a variable z. All these types have R
sort e in the indicated scopes. Use the following expressions
with names fresh for Γ. Write a for the list B,q,b,m.

    A(z,y) = ΠΓ.Πj:J. j z a (λd:e.y a e)
    F = λz:V.Πy:Y(z). A(z,y)
    p = λz:V.λy:Y(z). e→A(z,y)
    D = Πr:P→e.r p .

The empty Γ is allowed. In R we have F:V→e, p:P and D:e.
Indeed under y:Y(z) the call y a e has assignment z M m. At the
input m we need only join assignments. **The same join sorts
z M m at e**, since z is still a variable at V. Introduce the
lambda at e→z M m and apply j. Use the mixed rules through Γ.

**Joint recovery is equivalent to each of F handling V→e, p
handling P and D handling e in the empty context.** For sufficiency
of joint recovery, take any reduct. The only sites are in Γ and
the two copies of m. Join those copies, use joint recovery, and
repeat the same typing in the returned context. Conversely request
the given reduction of Γ and both copies of m. In D the neutral r
requires p. In p or F invert through the fixed binders to the call
of j. Its first m must have an assignment convertible to M by
lookup and inversion at Δ. This also gives a valid reduced telescope.
Drop the extra declarations by §3. Neither implication needs a
typing at an intermediate invalid telescope.

Now follow three specified contractions, leaving Γ and m alone.

    F v  →  Πy:Y(v).A(v,y)  →  Πy:Y₁.A(v,y)  →  Πy:Y₀.A(v,y)
    Y₁ = ΠΔ. e → (λn':q b.K(q b,n')) n .

The first two products have R sort e. The first uses exact
substitution. For the second, at the stored return use the R typing
of (λn':M.K(M,n')) m at e. Its introduction uses only M:e and
the variable n':M. Join the actual domain without reducing the
return. The declaration Y₁ itself uses the generic variable n.

**The last product has an R-typed reduct if and only if (4).**
In Y₀ the assignment at y a e is now K(M,m), before any trailing
reductions. Given (4), use n in both copies of m. The preceding
calculation sorts K(M,n). The input expected by j reduces from
e→v M n to e→K(M,n). This sorts the resulting product at e.
Conversely every assignment of the call inside the lambda in a
reduct must descend from K(M,m), allowing the later copy of m to
reduce separately. Inversion of the lambda forces a sorted reduct
of that assignment. Use the K calculation, remove the fresh
variables and transport back to Γ. This proves the equivalence.

This is the marked body of §7. The syntax of y a e has not
changed. Its old return could be sorted by a domain join. The
new one demands the missing introduction on m itself.

### The hidden products with that very declaration

Use

    r⁺ = λp:P.Πx:X.p v (x w⁺)
    r  = λp:P.Πx:X.p v (x w) .

In this display p is a **bound** variable. The types of x w and
x w⁺ from lookup are ΠΔ.w (q b) n and ΠΔ.w⁺ (q b) n. Each
converts to Y(v), since all three reduce to Y₀. This proves both
R introductions at P→e by joining the domain. The join cannot
simply be reversed. For example, before exposing the final e→
the normal w is in operator position. Once that product has
appeared its codomain is already K(q b,n). Neither choice gives
the unreduced codomain v (q b) n of Y(v).

Both r and r⁺ are **closed lower**. Test r. Its own empty test
uses normality. Take any upper input p′:P. Below any reduction of
Πx:X.p′ v (x w), the binder still has type X. Weaken p′ there.
The variable x is lower, w is upper, and x w is lower at Y(v)
by the lower-head rule and ordinary conversion. We proved v lower.
Thus p′ handles this list at e. Rebuild the product on its reply.
There is no further argument at e. Conversion covers r⁺.

Under just h:D consider these two **fixed subjects**.

    λx:X.λd:e.h r⁺ x e           λx:X.λd:e.h r x e .

There is exactly one step from the first to the normal second.
In both bodies each external argument and every application prefix
is lower. Indeed h and x are variables, e is lower at e and the
preceding test covers the only closed function argument. The
ordinary sortings of the returns follow also from the old
construction below and ordinary reduction.

Write t for w⁺ or w, and rₜ for the corresponding input. The
assignments from lookup and successive first products are

    h rₜ       : rₜ p             ⇀ Πx:X.p v (x t)
    h rₜ x     : p v (x t)        ⇀ ⇀ e→A(v,x t)
    h rₜ x e   : A(v,x t) .

Here p is the closed program above. Both shorter assignments
have R sort e, the second by the same domain join at Y(v).
All three assignments are shared after reduction of w⁺ to w.

**Old lambda.** In A(v,x w⁺), the call x w⁺ a e has assignment
K⁺(M,m) by exposing w⁺ M m. It is R-sorted at e. Indeed the
identity at M accepts m by a domain join and returns M itself.
So introduce at e→K⁺(M,m). The expected input of j and this
assignment both reduce to e→K(M,m). This gives A(v,x w⁺):e,
hence the old lambda at Πx:X.e→A(v,x w⁺). Lower the assignment
to Πx:X.e→A(v,x w).

**New lambda.** It has any R typing exactly when (4) holds.
Every assignment of h r x e is below A(v,x w) by variable
inversion and [first-product factorization](../research/claims/C068.md#which-product-is-relevant)
at both products. The inner introduction therefore forces some
R-sorted reduct of A(v,x w). Repeat the preceding Y₀ argument.
This time x w has no step, and the first product of w M m is
e→K(M,m). Thus even after reductions in Γ and in either copy
of m, the call under the inner test lambda has only assignments
below K(M,m). This gives (4). Conversely with the witness n of
(4) use it in both copies in A(v,x w), obtaining sort e just
as for Y₀. Lower the assignment of h r x e to this instance
before forming both lambda products. No R subject reduction is
needed.

By ordinary subject reduction the last product on the path from
F v has ordinary sort e and the new lambda has ordinary assignment
Πx:X.e→A(v,x w). For the former any historical ending at e needs the
literal R sort e. For the latter both require an R typing of
the new lambda. Thus a failure of (4) suffices for a historical
counterexample. Nothing here supplies one.

## 24. How much recovery is needed?

The distinction between **being able to type a term again** and
**being able to sort the type obtained** is essential. Here are
the precise strengths of §23.

**Normal declarations.** When Γ and m are normal, F,p,D are
normal too. The input has joint recovery by reflexivity.
Requiring any R typing of the second fixed subject on just these
data is equivalent to [Six](../research/claims/C103.md).

Indeed Six gives the sorted assignment conclusion of C103 for m
in the conversion class of M. Conversely use any normal telescope
Z, normal E with Z ⊢R E:e and compatible closed normal supply σ
as in C103. Take

    Γ = a:ΠZ.E               m = a σ
    B = ΠZ.e                 b = λZ.E
    q = λs:B.s σ             M = q b ↠ Eσ .

Here a denotes the single new variable. For empty Z these are
a:E, m=a, B=e, b=E and q the identity at e. Repeatedly joining
the next domain gives the stated R typings and m:Eσ. Every
assignment of m reduces from Eσ by the
[C088 spine calculation](../research/claims/C088.md#1-a-normal-call).
Thus (4) gives an R-sorted reduct of Eσ after dropping a.
This proves the closed test of Six.

There is a second consequence with **no input grammar for F**.

> Six holds exactly when, for every closed normal F with R type
> V→e, the call F v has some normal form with an R typing.

For the reverse implication the displayed F of §23 has just the
three indicated steps, so the last product must have a typing.
For the forward implication F v has a normal form even as a raw
term. If F is a lambda, substitute v in its normal body. Induct
over normal syntax. At a variable spine first normalize all
arguments. A replaced head v accepts zero, one or two arguments
without creating redexes inside the inserted terms. Both T and
n are used once and neither is applied. Any extra arguments
have a product in function position, so are stuck. Bindings
and rigid heads are structural. A normal F that is not a lambda
needs no step. Ordinary subject reduction now gives the normal
answer sort e and Six gives exactly that R sort.

In particular a failure of Six would give a closed normal F
handling V→e but **outside the upper class**. The one-argument test
with the lower input v fails. The first two reducts in §23 still have R
sort e. The distinction from §1 is that the R proof of F uses
the nonnormal q b inside an assignment. Normality of the written
term does not make this an N proof.

**Unrestricted data.** In Ω⁺ the test (4) on every input of §23
is equivalent to universal historical EP. In ★ it is equivalent
to EP in ★. So is the implication from the old to the new lambda
for those declarations D. In fact only the normal inputs just
used and the following other inputs are needed.

Assume the test. We have Six by the first part. On historical
failure take the closed W,M₀,N of §22 with W:e, M₀:e in R,
W exposing e→N as first product and M₀ ↠ N, with no R-sorted
reduct of N. By [C088 §§2–3](../research/claims/C088.md#2-a-change-of-type-in-normal-syntax)
represent M₀ by a normal E:e over a normal Z with closed normal
supply σ and Eσ ↠ M₀. The closed-supply premise used in those
sections is available **because** the normal tests have already
given Six. Keep B,q,b as above and take

    Γ = a:W                  m = a e .

Again m:N and M ↠ N, so this is an input. Every assignment of m
is below N by first-product factorization. Now (4) would sort a
reduct of N. This is impossible. Conversely EP gives the required
R typing of the new lambda on every input by §23. This argument
uses neither a claim that every loss has a normal witness nor
an unverified premise on normal representations.

Only W can be nonnormal in the last declaration D, meaning that
all redexes in D lie inside its one occurrence of W. But W cannot
recover a sort below the first product on a failure, and this
prevents joint recovery. A hidden loss in this form does not
by itself answer the question at the end of §22.

**When D always recovers.** Restrict the same test to declarations
D handling e. By §23 this is equivalent to the following question
for the inputs there.

> Does joint recovery always give a sorted assignment on some
> reduct as in (4)?

This question already includes Six. Its truth would also give
a response with a sorted assignment **after every request** on
Γ and m. Indeed first use joint recovery to get a valid reduced
context and a term with an R assignment in the class. They still
satisfy joint recovery by concatenation. Apply the proposed
result there. Conversely the stronger response includes the
empty request. This recovers an assignment at a convertible type,
not necessarily the unreduced type M.

For normal data the answer is exactly the Six test just proved.
For nonnormal data even joint recovery is not an assertion that
the types assigned to the recovered terms can be formed. Neither
a proof from joint recovery alone nor a construction of a failure
with it follows from the general case above. The next step is
to force or exclude (4) in this case, without treating Γ as fixed
when its declarations are themselves being reduced.

### Checks and limits

**Narrow Lean question.** Can one extract (4) from a typing of
a reduct of K(M,m) when m can reduce too? Lean 4.33.1 accepted
`readAny23` on stdin using [the earlier library](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3)
and only `propext` and `Quot.sound`. The hypotheses were just
e:e in the table, K(M,m) ↠ t and an R assignment to t. The
conclusion was exactly (4). The check uses
[Root.fromApp and fromLam](../formal/FrontierResearch/Root.lean#L23-L49),
[Thin.drop](../formal/FrontierResearch/Thin.lean#L118-L131) and
the same introduction inversion as in
[PrincipalSupply.readWrap](../formal/FrontierResearch/PrincipalSupplyTag.lean#L29-L43).
There was no normalization or functionality premise. The argument
about joint recovery and the fixed lower inputs is informal.

[receiver.py](../experiments/overnight-identity-r2/receiver.py)
uses three normal supplies, including the empty one and a dependent
declaration where a supplied e does not have the written type
(λa:e.a) e. It checks two choices of product output, the three
forced steps of F v, the unique step in the fixed subjects and the
two first products after one and two head steps respectively.
A further example moves a declaration and the two copies of m
independently. It checks R answers in 32 raw states of the call,
eight each of p,D and the last product, and eight combinations
of the inner K and its context. These finite positive checks do
not establish a class inclusion, a lack of other R proofs or
a solution of either question. The [printed formulation](../research/claims/C001.md)
is separate throughout.

## 25. One variable suffices even for joint recovery

The conditions on Γ,m in §23 allow invalid intermediate contexts
and impose no bound on the number of dependent declarations.
The following reduction removes that bookkeeping. It also shows
why preserving **every subject reduction step** from the original
context would not settle the question about stored types.

Keep V,v,Y,Y₀,P of §23. Fix

    S = ΠL:e.L                    o:S
    a = o Y₀                     H = Πp:P.Πz:V.Πy:Y(z).p z y
    G = λp:P.Πo:S.p v (o Y₀) .

The four closed expressions S,Y₀,H,G are normal. S,Y₀,H
have R sort e and G has R type P→e. In the one-variable context,
a has R type Y₀. This is the normal form of Y(v), so the domain
join at a is legal. In particular a is lower at Y(v) by ordinary
conversion and neutrality. Also G is lower. Given an upper p:P
test it in the extension by o on the lower list v,a. The answer
at e allows product formation, as in §23. The empty test of G
uses its normal typing.

**Theorem.** In a table with the mixed rules, each of the following
is equivalent to the question of §24 for declarations D handling
e. The equivalence compares the universal statements. A failure
in one test can give data of different size for another.

1. For the inputs in §23, joint recovery implies (4).
2. For every **closed** p:P in R handling P, in just o:S ask

       p v a ⇀* e→U     implies     some reduct of U has an R sort.

   For now require that U has **ordinary** sort e in o:S.
   Section 26 removes this premise for the handling test.
   Here ⇀* stops at the first product. Equivalently inspect G p.
   Its first product after one head step has domain S. Open it
   with the bound variable still fresh and use the indicated test.
3. In the two fixed normal declarations z:V,y:Y(z), let B have
   R sort e and handle e. Does some reduct of B[v/z] have an R
   sort in y:Y₀? One may instead ask this of B[v/z,a/y] in o:S.

One may **omit** joint recovery, handling P and handling e,
respectively, and obtain another set of equivalences. That set
tests the full historical question in Ω⁺, or EP in ★. These
parallel statements do not identify the two sets.

### Proof

**1 ⇒ 2.** Let p and its head path be given. In o:S take

    m = o H p v a e .

This is a variable-headed term. It has assignment U in R. Indeed
o H p v a has assignment p v a. Expose its first product and
apply to e. We will use the separate premise on U. In a
non-functional table, inversion of e→U:e alone might only supply
a different sort on U.

Every assignment of every reduct of m reduces from U. Only p
can reduce. Invert lookup and the first four applications. At
a changed p′ every such prefix assignment at o H p′ v a reduces
from p′ v a and hence from p v a. First-product factorization
at the last application gives the assertion. No assumption on
which R derivation typed p′ is needed.

If p handles P, then m handles U. After a request on p take a
further reply p′ exactly at P, since P is normal. Join p′ v a
with e→U. The join still has domain e and a return below U. Now
apply the last argument again. Thus the only variable needed
has **normal** declaration S. In particular every reduct of this
context is itself.

To apply 1 we need the three normal terms coding U. Either
version of 1 gives Six by §24. Thus the sorted-supply premise
of [C088 §§2–3](../research/claims/C088.md#2-a-change-of-type-in-normal-syntax)
holds. Represent the ordinary U:e under the already normal o:S.
This gives a normal Z with closed normal supply σ and normal
Z,o:S ⊢R E:e with Eσ ↠ U. In o:S put

    B₀ = ΠZ.Πo:S.e           b₀ = λZ.λo:S.E
    q₀ = λs:B₀.s σ o .

The binders in the first line are fresh copies. Joining domains
as in §24 gives q₀:B₀→e, b₀:B₀ and B₀:e, all in R. Now
q₀ b₀ ↠ U. Apply 1 to m in this conversion class. By the bound
on **all** assignments the resulting sorted assignment itself
reduces from U. In the version without joint recovery omit the
argument about replies and keep the same bound.

**2 ⇒ 3 with a.** Close B as

    p = λz:V.λy:Y(z).e→B .

It has R type P. When B handles e, each reduct of p recovers
P by the same introductions. The first product of p v a is
e→B[v/z,a/y]. The return has ordinary sort e by ordinary
substitution, using Y(v) ≡ Y₀. This supplies the premise and
2 gives the result.

**1 ⇒ 3 with y.** Run the same argument as for 2 with two
independent variables y:Y₀,h:H and use m=h p v y e. The same
proof works with this normal context in the representation,
abstracting and supplying both variables instead of o. This
yields the version retaining y directly from 1. Conversely its
conclusion implies the version with a by weakening and exact
substitution of a:Y₀. Thus we do not assume that typing reflects
an arbitrary substitution.

**3 ⇒ 1.** Take B=A(z,y) of §23. Joint recovery gives handling
of B at e by joining the two copies of m. In the version without
handling we use only its R sort. Under y:Y₀ this is precisely
the last product calculation of §23, now with y free. The same
calculation works with a in place of y. Indeed a has no step and
every assignment of a is Y₀ by lookup at S and normality.
The assignment under the dummy lambda must still descend from
K(M,m), with m now the input of §23. Obtain (4) as there and
drop the fresh variable. This completes both cycles of implications.

### How little of the substitution is visible

In 3 it suffices to test the shape used for **3 ⇒ 1**. There is
only one occurrence of z in the subject. It is the first argument
of j, bound by a product. There is only one occurrence of y,
as the head of the last call. Neither is used in Γ or m. The
open declaration of y, by contrast, uses z as a function.

For every input of this shape the **entire raw reduction graphs**
before and after the simultaneous substitution are isomorphic.
All steps are inside Γ or one of the two copies of m. Every
such step is available on both sides. The surrounding products,
neutral heads j and y or a, and the inner dummy lambda persist.
The inserted v is normal and j cannot pass it on. The two slots
can be read back at their fixed positions even if there are
equal subterms elsewhere. This holds for unbounded computations.
For comparison, the active occurrence z e e acquires two head
steps on replacing z by v.

So in this family the problem persists with no interaction of
the substitution with **subject** reduction. The two new steps
are in the declaration Y(v) of y. In a test on the original
proof as in §7 it is the sorting of the return of y B q b m e
that must respond to them.

## 26. Pull the first product back before the activation

Consider any p of test 2 handling P. Suppose p v a reaches
e→U as first product. We do **not** assume U has sort e, even
in D. Here is a reason for using the literal e at the domain
of the requested product.

**Origin.** For fresh z,y, the open call p z y reaches e→C
by head steps, with

    C[v/z,a/y] = U

literally up to bound names. Indeed follow the head path back
through substitution as in
[PredicateHead.openHead](../formal/FrontierResearch/PredicateHeadSplit.lean#L14-L25).
Until a substituted variable is demanded as head each step
lifts. A demand for y gives o Y₀ with a stack, which stays
variable-headed. A demand for z gives v with a stack. With zero
or one arguments it stops at a lambda, with two it stops at K
whose domain is a product, and with more it stops at a product
in function position. None reaches a product of domain e.
Neither substituted variable is itself a product or e. Thus
the open head result is already a product with domain e.
The unused binder is still unused since substitution for the
other names cannot remove an occurrence of that binder in this
literal result.

Both stack entries z,y must have been consumed. The reductions
of the operator before consuming each fresh variable can instead
be made under the corresponding lambda in p. Consuming that fresh
variable just renamed the binder. Hence

    p ↠ λz:L.λy:N.e→C .

The displayed result need not be R-typed at this point.

**Recover the open context first.** Handling supplies some further
R reply at P itself. The two lambda annotations of the reply
reduce to V and Y(z) by introduction inversion. Thus L ↠ V
and N ↠ Y(z). Return to the displayed reduct, change **only**
these annotations to the normal ones, and request any reduction
of C there. Handling still applies. Inverting the two lambda
introductions and product formation gives some further C′
with an R sort under z:V,y:Y(z). The dummy variable can be
removed by exact substitution of e. The sort may vary.

**Consequence.** The handling version of test 2 in §25 is
unchanged by removing the ordinary U:e premise. Indeed take
one such C′. In the open context B=e→C′ has R sort e and
handles e. Every later request on its return gets the same
calculation with some sort t and rule (e,t,e). Use test 3 to
recover a sorted reduct of e→C′[v/z,a/y] and invert the product.
This sorts a reduct of U. The other direction is immediate.
In Ω⁺ or ★ the unrestricted versions also imply the test with
no such premise by the corresponding historical EP, using
ordinary reduction at whatever codomain sort is available.

**Where to look on a failure.** Every open reply C′ above would
fail after the simultaneous substitution. Yet putting v for
z alone is exact in R, giving a sorting under y:Y(v). Hence
C′ must use y, and every proof of this sorting must fail the
§7 test for the change Y(v) ↠ Y₀. Otherwise it would give a
sorting under y:Y₀ and exact substitution would finish. This
restricts the return of **any** failing program in the handling
test, independently of how it was obtained. If p is upper at P
the loss is impossible, since the list v,a is lower and handling
the result at e would answer the first-product request. The gap
is whether handling P alone suffices.

### The failure would already be visible in p v

In fact every failure of the handling test has the following
**closed** witness below that very call p v, without supplying a.
With the C′ just obtained,

    p ↠ p′ = λz:V.λy:Y(z).e→C′
    p′ v → λy:Y(v).e→C′[v/z]
         → λy:Y₁.  e→C′[v/z]
         → λy:Y₀.  e→C′[v/z] .

Here Y₁ is from §23. The first line has an R typing of p′ at P
by construction. The first call contracts at the exact argument
v. The next step has the closed normal domain e, so
[C074](../research/claims/C074.md) preserves an R typing under
this change of annotation. The **last step alone** would lose
every R typing on every reduct. Indeed an introduction below
the last lambda requires some sorted reduct of C′[v/z] under
y:Y₀, by product inversion. A reduct of the declaration cannot
help since Y₀ is normal. Remove the dummy binder and substitute
a to contradict the failure at U. The indicated steps leave
the return expression untouched. They need not be the only
available reductions in the subject.

Conversely for p of this literal form, if the indicated last
lambda has no R-typed reduct, then C′[v/z] has no sorted
reduct under y:Y₀. Otherwise the two mixed rules would rebuild
the lambda on that reduct. This is a failure of the version of
test 3 with y retained when C′ has R sort e and handles e.
If only p′:P and handling of P are given, use B=e→C′ in
test 3. Its sorting at e follows from inversion at p′ and
lowering the body assignment to e. Handling follows from the
same inversion on replies to reductions of C′. No change of
a recovered codomain sort to e is inferred from functionality.

This gives a concrete choice for attacking the gap. Start at
the generic two-variable proof, where all requests have replies,
and change Y₁ to Y₀. A proof that assumes p upper would already
assume success on the very list we need to test.

### Evidence

**Lean question.** If p reduces before the variable-headed
observation is typed, must every assignment still reduce from U?
Lean 4.33.1 accepted `oneReceiver` on stdin with `propext` and
`Quot.sound`, using [the same earlier imports](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3)
Root, Thin and TwinStream. The statement permits any lookup o:S,
any three domains in H with the displayed bound-variable return,
arbitrary p,v,a and last argument, and a first product of p v a
with arbitrary domain and unused binder. Given a reduct of the
five-argument observation and any R typing of it, the conclusion
is reduction from the original return to that assignment. No
typing of the unreduced observation or handling premise was
assumed. This checks the bound only.

[receiver.py](../experiments/overnight-identity-r2/receiver.py)
also tests these fixed types, both head exposures and the
unchanged reduction graph. For the moving example it checks
eight vertices and twelve edges by direct comparison of the
two independently generated graphs. It checks a selected
assignment below the return on every reduct of the observation.
The active control z e e does create a redex. The universal
tests, the open head lift and their implications are informal.
No negative instance of either test is known.

## 27. Exposing the exact value after several substitutions

**Question.** Suppose [Six](../research/claims/C103.md) holds.
Could the hidden product in §24 still come from an ordinary
application of programs built from normal pieces, if the inputs
themselves can be built by earlier calls? The issue is the *exact*
return. A normal representative reducing to a program can expose
a product with extra redexes still inside its return. A sorted
reduct of that earlier return would not suffice.

Here is a class for which the answer is **no**. This is a
conditional ordinary proof. It does not assume that Six settles
arbitrary declaration changes.

**Comparison with the earlier proof.** Send is the G of
[head delivery](2026-12-14-head-delivery.md#why-the-exact-term-matters).
See [Program](../supplements/head-delivery/HeadProgram.lean)
and [Closure.program](../supplements/head-delivery/HeadClosure.lean).
The earlier proof works in covered contexts, allows normal actuals
in the target, and already handles dependent application and
repeated substitutions. Its substitution rule has a normal,
R-typed template **and a normal R-sorted assigned type**.
Rule 3 below starts with an ordinary normal template at a
possibly nonnormal type. This proof uses two normal pieces
and specializes them by prefix induction. It also tests an
arbitrary delivered value at a sortable type by K. No strict
inclusion between the presentation classes is asserted.

### The class and result

Use e:e and the mixed rules throughout. Fix a **normal**, ordinarily
valid context Γ, possibly empty. Use the following finite derivations
of m:T, only at ordinary judgments with an ordinarily sorted T.
All references to types in these rules use D.

1. Start with any normal m. Its assigned type need not be normal.
2. Allow conversion and application at dependent products.
3. Take a normal Δ, a normal L with Δ ⊢ L:B, and give the
   variables of Δ values in the class in Γ. Require each to
   have the corresponding type **after** the preceding values
   are supplied. Include Lσ:Bσ for this list σ.

Require Δ valid and B sortable there. Rule 3 is simultaneous.
A later value may itself have been made by rule 3 with earlier
values. Its unspecialized type need not fit the intended slot.

**Claim.** Under Six every judgment in this class has a reduct
n of m with an R assignment U convertible to T and an R sort
on U, all in Γ. At T=e this gives n:e by lowering. Moreover,

    m:e in the class,    m ⇀* e→N as first product
      implies    some reduct of N has an R sort.                   (5)

Neither conclusion assumes normalization. The first conclusion
over all inputs conversely implies Six. Apply rule 3 to E and
the ordinary conversions of the closed normal supply in
[C103](../research/claims/C103.md), then lower to e.
Thus allowing these finite constructions adds no strength to
that test. The proof of (5) will give a literal head computation
to m before looking inside it.

### Calculating with normal syntax

Call a normal expression in Z,Γ with a normal R assignment,
itself R-sorted, a **code**. Use normal R-valid Z with a closed
normal supply q as in [C088 §1](../research/claims/C088.md#1-a-normal-call).
Its value here means its unreduced instance at q, leaving Γ free.
A code at T has assignment specializing to a type convertible to T.
It suffices to check this comparison, since T is ordinarily
sorted. Use Six also to recover validity of normal contexts.
All the calls to [C088 §§2–3](../research/claims/C088.md#2-a-change-of-type-in-normal-syntax)
below have their closed-supply premise by Six.

We use three facts.

* A prescribed ordinary expression at a sortable type has a code
  with **convertible** value, by C088. In particular we may
  represent an arbitrary family used only for a type comparison.
* For a **normal** L:B in Γ one can require a value reducing
  to L by head steps. Represent B at its sort by B′. Add a
  parameter of type ΠΓ.e→B′ with closed normal actual
  λΓ.λd:e.L. The actual has ordinary type ΠΓ.e→B. This type
  has sort e, so C103 gives an R assignment convertible to it.
  Apply the parameter to the variables of Γ and to e. The head
  steps are just the supplied lambdas. This is the
  [closed selector of C103](../research/claims/C103.md#from-closed-supplies-to-open-normal-judgments).
* Given codes with values f and a at Πx:A.B and A, form an
  application code whose value is f₁ a₁, with

      f₁ ⇀* f           a₁ ⇀* a .

  Indeed concatenate independent parameter blocks and weaken.
  Represent the two ordinary formation premises by normal A′,B′
  at the prescribed input sorts under Γ and Γ,x:A′. Keep
  the given rule. Use C088 §2 to change the two codes to normal
  neutrals at Πx:A′.B′ and A′. Each change computes at the
  **head** to the previous value. In the notation of C088 it
  supplies the projection, the closed copy, q, the variables of
  the local context and the last dummy. No step inside the copy
  is needed. Apply the two neutrals. The assignment is normal
  by neutral substitution, R-sorted by exact substitution,
  and specializes to a type convertible to B[a/x]. Here a in
  the last formula is the old value.

The third fact also applies under further arguments by repeating
it. A new wrapper on the operator disappears on the head path.
A wrapper on an argument can stay there indefinitely. For this
reason we arrange to call the argument or discard it before
exposing the product.

### Passing a value unchanged

For m:T in Γ and T:s, write

    Send(T,m) = ΠR:T→e. (Πu:T.R u) → R m .

It has sort e. A **sender** for m:T is a code at Send(T,m)
whose value c satisfies, for arbitrary fresh inputs R,k,

    c R k ⇀* k m .

This equality at the end of the path is literal. The same
prefix works under substitution for R,k and with more arguments
on the stack. Conversion of T preserves this property.

First let L:B in a normal Δ with L normal.
Represent B:s by B′:s over Z,Δ with closed actuals q. Define

    J = ΠZ.ΠΔ.Πu:B′.Send(B′,u)
    j = λZ.λΔ.λu:B′.λR:B′→e.λk:(Πv:B′.R v). k u
    l = λh:J.h q Δ L .

Inside j the occurrences of B′ use the displayed Z,Δ. The Δ
after q in l means the free variables in order. J,j are closed
normal and l is normal in Δ. In D, j:J and l:J→Send(B′(q),L).
Use conversion for L in the last call. All required products
form by the mixed rules. No normalization of B was used.
Use the second and third facts on l and j. The operator
exposes l, which calls its argument as head. That argument
exposes j. After consuming q and the local variables, j receives
**L itself** from inside l. The result on R,k is k L. Empty
lists work the same way.

### Substitution with only specialized agreement

Suppose each entry of σ from a normal Δ to Γ has a sender
at its specialized declaration. We first show that for every
normal L:B in Δ with B sorted there, a code at Bσ can reach
Lσ **by head steps**. Induct on the length of Δ. The empty
case uses the second fact above. Write the last step as

    Δ = Δ₀,x:A            σ = ρ,a .

The earlier result gives a code reaching literally

    (λx:A.λd:e.L)ρ .

This expression before substitution is normal. Its type
Πx:A.e→B is sorted at e even if B has some other sort.
Apply the sender for a:Aρ to a code representing the family

    λx:Aρ. e→Bρ

and then to the code for the earlier lambda. Here ρ leaves x
bound in Bρ. It is enough for the family to be convertible to
the indicated one. The lambda code has the required ordinary
type by conversion. Finally apply a code for e. By the third
fact the value computes, omitting head wrappers, as follows.

    cₐ R k d′   ⇀*   k a d′
                 ⇀*   (λx:Aρ.λd:e.Lρ) a d′
                 ⇀*   Lσ .

The k in the first line includes any delays on that argument.
It is used as a head. Neither R nor d′ survives. In particular
a was delivered literally, with no appeal to a common reduct
inside L. This proves the induction step.

Now apply this result to the two normal pieces l,j above,
using weakening for j. Compose their codes as before. The
head run delivers k (Lσ), so it gives a **sender** too.

For application of any two terms with senders in Γ, represent
the ordinary product Πx:A.B by Πx:A′.B′ as in the third fact.
Use the normal telescope

    Z,Γ,h:Πx:A′.B′,u:A′

and the normal expression h u. Supply the closed actuals of Z,
the variables of Γ and the two given values. The first two
groups have senders by normality. For the last two use ordinary
conversion after supplying the earlier groups. The substitution
result gives a sender for the application with its exact argument.
This finishes induction over the class. No new parameter needs
a closed normal actual containing a nonnormal payload.

### Reading the result at a hidden product

Take the sender and a normal generic representative m′:T′ of
m:T from C088. Use its R sorting of T′. Change the sender code
at the root to a normal neutral of exact generic assignment
Send(T′,m′). This again preserves delivery by head steps.
In generic syntax apply the neutral to

    λu:T′.e            λu:T′. e→K(T′,u) .

Here K is from §23. Reduce the *assignment* after the first
application to (T′→e)→e. Both arguments are normal, so this
gives a normal W:e in R over the combined Z,Γ. With the
corresponding q its first product is precisely

    W(q) ⇀* e→K(T′(q),m) .

In Γ add g:ΠZ.ΠΓ.W, using bound copies of Γ inside the type.
The normal subject g q Γ e has R assignment K(T′(q),m) by
the domain joins of C088. **Every** assignment reduces from
that one by inversion and first-product factorization, as in
[PrincipalSupplySpine](../formal/FrontierResearch/PrincipalSupplySpine.lean).
That assignment is ordinarily sorted by the K construction.
C103 on the normal subject in this normal context gives a
sorted assignment. Drop g, then use the inversion in §23.
This gives the required reduct with a sorted assignment in
the original conversion class.

At T=e take T′=e. Instead choose the second argument to be
λu:e.u. The resulting W(q) now reaches m by head steps.
If m exposes e→N, the same normal spine calculation forces
a sorted reduct below N. Ordinary product inversion supplies
some ordinary sort on N after removing the unused binder.
This proves (5). A third choice λu:e.e→u exposes e→m
literally. It permits a normal spine to carry m as its greatest
assignment, a fact used below.

### Controls

[send.py](../experiments/overnight-identity-r2/send.py) uses
f:e→e,x:f e, with i the identity at e. The first value is i.
The second is made from f e. Generically that expression has
type e, which is not convertible to f e. At f=i the agreement
holds. The test delivers K(i e,i e) inside e→ in fourteen head
steps, with both occurrences of i e intact. It checks the
normal variable spine and two possible product outputs on
the delivered expression. A second code inserts an identity
around the return. It has a different first product, despite
agreement after one more contraction in the return.

An open test uses y:ΠF:(e→e).F e. The normal y i has the
nonnormal assignment i e. The two normal pieces l,j use a
parameter p:e→e with actual i to represent this assignment by
p e. The K test receives y i literally in seven head steps.
These are finite positive tests, independent of the assumption
Six. The general construction is informal.

## 28. Replacing a nonnormal declaration by a normal call

Two consequences pin down where a loss can still occur if
Six holds. The first concerns *which reductions* one requests.
The second concerns *which declarations* one can use. The
second does not require normalization of the declarations.

### Contractions outside binders

The class of §27 is closed under any finite sequence of beta
steps reached only through application nodes. This includes
steps in arguments. Keep the same ordinary assignment.

Here are the details for an arbitrary multivalued table. A
class derivation of an application splits into class derivations
of its operands at some product and its domain, with the result
convertible to the stated assignment. For rules 1 and 3 use
ordinary application generation on the normal template and
apply the same rule to each child. A template that is just
a variable may have received the whole application. In that
case descend into the given derivation of that image. Rule 2
is direct. This also proves the corresponding inversion for
a lambda. It is

    (λx:A.L)σ    with    Δ,x:A ⊢D L:B

for normal Δ,A,L, class inputs σ and a sorted product Πx:A.B
specializing to a type convertible to the assignment used.
Use the identity list for a normal lambda and chase variable
templates as before. These descents use the given finite
derivations. At an application of this lambda, product
injectivity allows converting the argument to Aσ. Append it
to σ and use L as the next normal template. The contractum
has the required assignment by ordinary conversion. Induct
through surrounding applications using the splitting above.
When an argument changes, the two dependent returns convert
and ordinary substitution sorts them.

Consequently §27 gives a sorted assignment on a further
reduct **after every such request**, even when the program
does not terminate. In particular, take the input p of §25
in this class in the empty context. In o:S weaken its finite
derivation and apply to v,a, which are normal. Equation (5)
answers the product test. Handling P is unnecessary here.
A failure of that test under Six needs a program outside
the class.

There is no general closure under a binder. In any member of
the class, the function lambda of each literal redex has no
free occurrence of a variable bound **above that redex** in
the term. For rules 1 and 2 this follows from normality or
by forming an application at the root. For rule 3 any new
redex in the normal template has a lambda supplied for a
variable. Capture avoidance proves the assertion for it and
for all copied redexes. In ★, with i₀ = λu:e.λv:e.u,

    λx:e.f x e     with f supplied by i₀
       gives   λx:e.i₀ x e   →   λx:e.(λv:e.x) e .

The first instance belongs by rule 3. The second violates
the necessary condition. Of course one more step repairs it.
[send.py](../experiments/overnight-identity-r2/send.py)
checks this example including the surviving bound index.

### A larger class of target contexts

Allow the three rules of §27 over a possibly **nonnormal**
R-valid Γ for the purpose of the next test. Still require
normal templates in normal Δ. In each prefix before a
declaration x:A of Γ ask for a reduct A′ of A such that

    e→A′ : e     belongs to the class in that prefix.             (6)

This suffices if A′ itself belongs at a sort with an axiom.
Use the normal template e→u with that sort as the declaration
of u. Alternatively a normal A′ always works by ordinary
reduction on the old declaration and rule 1. Thus weakly
normalizing declarations are included even at unsorted sorts.

**Claim under Six.** In every such Γ the conclusion of §27 on
sorted assignments still holds. For a **normal** subject at
an ordinarily sorted type the subject itself gets a sorted
assignment in its ordinary conversion class. With normal
subject and normal type the exact ordinary judgment has an R
proof, including a bare target sort without an axiom. In
particular [C089 Five and Seven](../research/claims/C089.md)
succeed with these target contexts.

**Scope of the argument.** The reflection used here is a
special case of the earlier [neutral reflection theorem](2026-12-14-neutral-reflection.md#why-the-substitution-reflects-typing)
and [Lean proof](../supplements/neutral-reflection/NeutralReflect.lean).
The fresh spine construction is a way to meet that theorem's
hypotheses. We give the proof with distinct fresh heads to
specify what happens on the §27 inputs. The raw closure under
weak-head steps and an obstruction under a binder were studied
for [Made](2026-12-14-binder-capture.md#why-templates-cannot-give-w).

### Construction and reflection

Replace Γ in order by a normal R-valid context Θ. Map each
variable to a normal variable spine in Θ. Use a fresh head
for each, and call the map ρ. Each image of x:A will have
an R assignment below Aρ and **every** R assignment of that
image will be below Aρ. This last property will hold also in
extensions, with the corresponding weakening.

At a prefix these properties give an ordinary substitution.
For each next variable, the required type is ordinarily
sorted by the substitution constructed so far, so conversion
is legal. Also a class derivation in the old prefix becomes
one in the normal prefix. The image of a normal subject stays
normal by neutral substitution. Application, conversion and
the input lists for rule 3 transport directly.

Apply this to (6) and use the head construction of §27 with
the identity consumer. Obtain a normal W:e over Z,Θ with
closed normal q and

    W(q) ⇀* e→(A′ρ) .

Adjoin a fresh g:ΠZ.ΠΘ.W and choose g q Θ e for the image
of x. Its assignment is A′ρ and every assignment in any
valid extension reduces from A′ρ. This follows from lookup
at g and the same first-product calculation as in §27.
Since Aρ ↠ A′ρ, both properties hold. In particular we
did not have to make A′ a valid new declaration in Γ.

For clarity, the reverse implication on R proofs is

    Θ ⊢R mρ:U    implies    U = Vρ and Γ ⊢R m:V for some V.       (7)

Two raw properties matter. The map on terms is injective.
An image headed by an old variable's fresh head has a fixed
initial list for that variable. Remove exactly that many
arguments, then read back any further arguments recursively.
This uses distinct heads even if one initial list contains
another head. Under binders map the new names to themselves.
Also every beta reduction from an image lifts to the same
reduction before mapping, since every inserted spine is
normal and cannot be a lambda. In particular convertibility
of images reflects by confluence.

Prove (7) by induction on an R proof allowing a suffix of
unchanged local names with declarations mapped by ρ, valid
on both sides. One may use lookup and axioms in valid
contexts and omit trailing weakenings by moving their
premises into the larger context. This presentation follows
by weakening the constructor premises and lifting under
binders. For an old variable use the bound on **all**
assignments and lift its reduction. A suffix variable uses
lookup. Use reduction lifting at the assignment rule. A
product has the same constructor before mapping. Recover
its domain sorting first and extend the two contexts for
its body. At application the recovered function assignment
must be a product since no variable image is a product.
Injectivity matches its domain to the argument assignment.
Substitution commutes with ρ. At a lambda, take the domain
sorting from the formation premise, recover the body's
assignment under that binder, then apply induction to the
formation premise with this recovered codomain. Its image
is exactly the codomain in that premise. To measure this
induction one can count the domain subproof of formation
under any trailing assignment reductions, all below the
introduction. This proves (7), including stored sortings.

Now transport the given ordinary judgment to Θ, apply §27
there and lift the subject reduction. Reflect the returned
assignment and its sorting successively by (7), then reflect
conversion. For the normal conclusions use C103 directly
on the normal images. This proves the claim.

**Limit.** In §24 with the sole declaration g:W a failure
under Six would preclude (6) for **every** reduct of W.
The same holds at some declaration of any failed C089 Five
or Seven test.
The example under a binder above does not settle whether
every R-sorted declaration admits (6).

The same [script](../experiments/overnight-identity-r2/send.py)
uses X:e, y:i X, F:X→i X where i is the identity at e.
Its three replacement spines are g e, h g e, j g h e. It
checks the shortened assignments in a normal context and
the K tests of F y before and after replacement, also with
one extra beta step under the inner binder. This checks
examples, not the universal bound or (7).

## 29. When no reduct can meet the condition on declarations

The answer to the last question of §28 is **no**, even for a
closed R-sorted declaration in ★ handling its sort. In fact
the hidden-product problem can be confined to the other side
of that boundary. One can require *every* redex of *every*
reduct of the closed declaration to have a function mentioning
the same outer binder. The mentions need only be inside binder
domains. Nontermination alone would not prove this.

**Credit and distinction.** The very same extra binder
X→X and argument λv:X.v occur in the
[earlier ★ construction](2026-12-14-binder-capture.md#why-the-class-is-strictly-larger)
with a [kernel-checked instance](../supplements/binder-capture/CaptureSeed.lean).
Its [tag argument](../supplements/binder-capture/CaptureMark.lean)
and [Hard comparison](2026-12-14-binder-capture.md#why-the-full-question-remains-here)
already obstruct representation even in the full C107 problem.
Here we apply the modification to the **entire potentially losing
term**, prove reflection on residuals in the indicated tables,
and use it at a single identity step on the closed declaration.
The earlier checked example does not certify (8) or §30.

### An unused parameter after each ordinary one

Begin in a table S with the mixed rules at e. For the
multisorted construction add one fresh sort α, with just

    α:α       (α,s,s) for every s including α       (e,α,e) .

In ★ alone one can instead take α=e and keep the table
unchanged. Write X for a fresh variable X:α or for the
literal α. Put H = X→X and i = λv:X.v. Both are normal
and we have H:α and i:H. In particular H has only sort α.
For each choice of X translate terms of S as follows. Write
a superscript + for translation, and use fresh dummy names d.

    s⁺ = s                     v⁺ = v
    (Πv:A.B)⁺ = Πv:A⁺.Πd:H.B⁺
    (λv:A.b)⁺ = λv:A⁺.λd:H.b⁺
    (f a)⁺ = f⁺ a⁺ i .

The added binder d is unused. The only free occurrences
introduced of the open X are inside lambda or product domains.
Translation commutes with substitution of the old variables.
One beta step translates to two, first at the original argument
and then at the unused one. In particular it preserves reduction
and conversion. Translate a context in order under the fresh
variable when present. Both D and R derivations translate.
For products and lambdas the added product preserves the
codomain sort by (α,s,s), so the old product rule still
applies. For applications use the two arguments in order.

### Reading back any R proof after reduction

Use the same grammar allowing additionally

    (λd:H.u) i      with d unused

anywhere a translated term is allowed. Call its terms residuals.
The old variables and sorts are the atoms. The formation clauses
for the two binders still insert the displayed second binder.
Application still inserts i. The extra clause is unambiguous
because the two application shapes have a lambda and an
application, respectively, to the left of the last i.
Write |u| for removal of all extras, including the entire
extra call around u in the displayed clause.

Residuals are closed under substitution for the old variables
and under arbitrary compatible reduction. An original redex
becomes the extra call after one step. Its removal has no
effect on erasure. The two rigid fields H and i never step.
Thus each step erases to zero or one step, also in annotations.
Every residual u reduces to |u|⁺ by removing just the remaining
extra calls. In particular

    m⁺ ↠ u   implies   m ↠ |u|   and   u ↠ |u|⁺ .

**Reflection.** For a context of residual declarations with
the optional X:α in front, erase those declarations and drop
the extra parameter X. Whenever u is a residual,

    u:T in R   implies   T is a residual and |u|:|T| in R
                          in the erased context.                (8)

Here X and inserted dummy names are excluded as atoms in
residuals. They can occur in the specified extra fields. The
same proof permits context entries d:H for the unused binders
and drops those entries too.

Induct on R, recovering erased validity on declarations in
order. As in (7) one may use constructor proofs in valid
contexts. Lookup of an old name and axioms are immediate.
No new axiom starts at an old sort. Assignment reduction uses
the projection just proved.

* At Πv:A.Πd:H.B, inversion and induction recover the domain
  sort and the sort of B. The dummy product has exactly the
  selected sort of B since its domain has only sort α.
  Both input sorts of the outer rule are old, so that rule
  is available on erasure. This proves the formation case
  including its output.
* At λv:A.λd:H.b take the introduction before any final lowering,
  with body assignment D. Inverting the inner lambda gives b:C
  with D below Πd:H.C. By induction C is a residual. Hence
  D = Πd:H.C′ with C ↠ C′. The domain cannot change. The
  **actual formation premise** of the outer introduction sorts
  D. As above it therefore sorts C′ at the required second
  input. Erase the typing of b, lower to |C′| and introduce
  using this rule. We did not presume agreement with the sort
  used to introduce the inner lambda.
* At f a i, invert twice. Apply induction to the typing of f
  at a product. By the grammar that product is Πv:A.Πd:H.B,
  and a:A. Every result assignment is below B[a/v]. Indeed
  the assignment used for f a can be lowered before applying
  i, but it must be below Πd:H.B[a/v]. The dummy remains
  unused. Erase the two premises, apply and lower.
* At the extra call, invert its application and introduction.
  Its body assignment is a residual by induction and so
  omits d. Every result is below that assignment. Drop d
  and lower on the erased side.

This proves (8). For the abstraction case the outer domain
sorting is obtained first from the smaller product proof,
as in (7). No erasure of an arbitrary untyped context is
required. For a translated valid context the erased validity
is already given.

Consequently **loss of every sorted reduct is preserved and
reflected** by translation. One direction uses (8) on any
purported sorted residual. The other translates a successful
reduct. Also, at e, handling is equivalent on the two sides.
Respond to a request on the right by first reaching the finished
translation of its erasure. In the other direction translate
the request and erase the reply.

The restriction on α is substantive. Take two self-typed
sorts e,p with rules (e,e,e), (e,e,p), (e,p,e), (p,e,e).
The product p→p has no sort. Using e for α and X=e gives
the translated p→((e→e)→p), which has sort e. Adding
(α,p,e) to the fresh construction would likewise admit an
unwanted sorting. The one-sort choice works in ★ because
there is only one possible output.

### A declaration with no eligible reduct

Use open X. In a residual every lambda which can be the
function of a redex still mentions X. A translated lambda
has λd:H as its immediate body. An extra call has H as
its own domain. Both survive until that lambda is consumed.
This says nothing about an arbitrary reduction **after**
replacing X. Keep it bound by a product.

Take T₀ from [C018](../research/claims/C018.md) in ★ and
form

    P = ΠX:e.T₀⁺ .

This is closed and R-sorted at e. It handles e by §4 and
the preceding calculation, applied under the normal binder.
It has no normal form. The translated unfolding still places
the next term strictly inside a persistent path of products,
or one can erase a normal residual to obtain an impossible
normal form of T₀. Thus every reduct has a redex and every
such redex uses the outer X in its function. By §28 neither
P nor e→P admits any reduct in the class. In particular (6)
can fail for a declaration that always recovers. This is an
unconditional control, not a counterexample to EP.

## 30. A single identity step with all redexes under one binder

The preceding control does not make (6) necessary. But removing
the inputs that pass (6) still leaves the **full** hidden-product
question, even when the same binder is responsible for every
syntactic exclusion in §28.

**Conditional theorem.** Failure of historical EP in some
specification is equivalent to existence of the following
data in a finite specification. One can instead ask for
the data in a finite table tagged inside Ω⁺, with e and α
the two indicated **table sorts**. Separately, failure in ★
is equivalent to the one-sort version in ★.

* V,W are closed of R sort e, both of the form ΠX:α.U.
  The change V → W is one contraction of an identity at a
  bound variable with its exact declared type. It changes
  only a subterm of the declaration of g below.
* In **every** reduct of each declaration there is a redex.
  Every redex's function lambda mentions that same outer X.
  Every occurrence of X lies inside a lambda or product
  domain. In particular no reduct satisfies the necessary
  condition of §28.
* Under g:V the normal subject λd:e.g α e has type e→M
  by R, with M:e in R. Under g:W it has the same ordinary
  judgment and **no R type at all**. The same pair works
  also for λX:α.g X e, now with a dependent return.
  All inputs in either body are variables or literal sorts.
  The last parameter is unused in the first product exposed
  after supplying the first argument.

The theorem requires no assumption of Six. These are
restrictions on a hypothetical witness, not evidence of
its existence. In particular V and W need not be normal,
and their universal syntax condition is not a finite search
criterion.

### Construction

Use [C106](../research/claims/C106.md) in its test table for
the desired question. Temporarily call this table S. Recall

    J  = ΠY:e.ΠF:Y→e.Πy:Y.F y
    J′ = ΠY:e.ΠF:Y→e.Πy:Y.F ((λv:Y.v) y)
    D = J→J′            D₀ = J→J             a = λs:J.s .

On failure there is an h:D ⊢R b(h):e with b(a) lost. Use
the particular b with **one occurrence of h**. In
[FixedPredicateOnce.body and unaryLoss](../formal/FrontierResearch/FixedPredicateOnce.lean)
the tag uses an h-free assignment and the term
[once](../formal/FrontierResearch/FixedPredicateIdentity.lean#L17-L19)
has h only in h s. The frame and the type of once are
independent of h. This choice of the witness matters for
the number of contractions below.

Work over X:α with the added rule scheme of §29, or within ★.
Binder names in the translated data avoid X. Put

    B(h) = Π_:T₀⁺. (b(h))⁺         I = λr:D⁺.r
    V(X) = (λh:D⁺. e→B(I h)) a⁺
    W(X) = (λh:D⁺. e→B(h)) a⁺
    V = ΠX:α.V(X)                  W = ΠX:α.W(X)
    M(X) = B(I a⁺)                 N(X) = B(a⁺) .

Here T₀ is the same closed ★ term used at e. It is included
only to guarantee a surviving redex independently of Six.
The implication about loss holds on deleting this extra
product everywhere. The old h occurs once in B, since
translation creates no copy of an old variable.

We have D⁺ ↠ D₀⁺ and a⁺:D₀⁺ in R. In h:D⁺, both h and
I h have the exact assignment D⁺. Thus both bodies B have
sort e. The call I a⁺ also has that exact assignment by
reducing the input domain alone in the assigned product.
This sorts M(X) by exact substitution. The two outer calls
sort at e by the same join, proving V:e and W:e. All
calculations work also with literal α in place of X.
The indicated step is just I h → h. The **first products**
are

    V(X) ⇀ e→M(X)          W(X) ⇀ e→N(X) .

The domain D⁺ of the selected identity itself has just
two steps to its normal form. Inside the argument to F,
(λv:Y.λd:H.v) y i reduces first to (λd:H.y) i, then to y.
There are no other redexes in D⁺. Both steps retain R
sort e by exact substitution at the displayed arguments
and formation of the surrounding products.

The other step I a⁺ → a⁺ gives M(X) → N(X). This gives
ordinary sort e on N(X). No reduct of N(X) has an R sort.
Its last field is the translation of b(a). Any sorted
reduct of the product would sort a reduct of that field.
Drop the unused binder by strengthening and apply (8).
The same argument works for N(α).

In g:V expose the first product after applying to α,
then supply e. This gives g α e:M(α), hence the stated
old lambda type with M=M(α). With X bound instead, introduce
at ΠX:α.M(X) using (α,e,e). The new ordinary judgments follow
by context conversion. But every assignment of g α e under
g:W reduces from N(α), by variable inversion through the first
application and first-product factorization at the second.
Likewise every assignment of g X e reduces from N(X).
Inverting any introduction sorts one of these assignments.
Strengthen away g and the unused d when present. This is
impossible by the two losses. Both historical endings would
require an R typing of the subject. This also proves the
converse. The [printed rule](../research/claims/C001.md)
is a separate question.

### Why the dependence survives every reduction

Before either outer call contracts, its lambda still mentions
X through D⁺. The translated product at the top of D⁺ keeps
its extra domain H through any reduction. The same applies
to the inserted identity as long as it remains. Inside the
old translated syntax every lambda still has the immediate
extra binder, or is itself a lambda with domain H or X.
More explicitly, before the reduction, every lambda in
the two declarations satisfies at least one of these three
conditions.

1. It has domain H or X.
2. Its immediate body is a lambda of domain H.
3. Its domain is D⁺ or a reduct thereof.

All are preserved for each surviving lambda. The relevant
domains H, X and reducts of D⁺ refer to no surrounding
variable except X. In case 2 the inner lambda cannot be
consumed *inside the body of the intact outer lambda*, since
the body is that lambda itself. At contraction each copied
lambda retains its property by capture avoidance. The
occurrences of X in inserted domains stay there, since the
domains H and X are inert and the domain D⁺ retains its
translated fields. In particular substitution never extracts
a binder annotation as the result of a beta step. There is
always at least one redex, since the product with domain T₀⁺
is never discarded. It is inside the permanent return and
independent of h. This proves the required property even
when reductions inside annotations and the chosen identity
are interleaved.

### Tables and scope

For the universal direction start from the supplied data
in Ω⁺ and the fresh extension in §29. Only finitely many
sorts and entries occur in the positive proofs, the terms
and the displayed conversion paths. Restrict to these
sorts and entries, retaining the mixed rules and the stated
fresh rules on them. The losses persist by inclusion.
Tag this finite table inside Ω as in [C024](../research/claims/C024.md)
and include it into Ω⁺. An R typing of the new subject
could be reflected back. On a context and subject using
only this tag, every R assignment uses only the tag. Induct
on typing, since no axiom on a tagged sort nor product rule
on two inputs of this tag can introduce an external sort.
In the abstraction case first use the body assignment to
control the product premise. This is the same restriction
as [Guard](../formal/FrontierResearch/Guard.lean) and
[Universal](../formal/FrontierResearch/Universal.lean).
No raw reduction introduces a sort. Thus no extra R typing
appears. This argument does not identify the tagged e with
the ambient new sort of Ω⁺. In ★ neither extension nor
tagging is necessary.

### Evidence

**Narrow Lean question.** Could lowering between the calls
f a and f a z give an assignment outside the bound in (8)?
Lean 4.33.1 accepted `unused29` on stdin with
`propext` and `Quot.sound` using
[the same earlier library](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3).
In any table, suppose each product assigned to f in R is
Πv:A.Πd:D.C with d unused in C. From f a z:T in R one
gets such a product assigned to f, a:A and C[a/v] ↠ T.
There was no assumption on z, D or the sorting of the
product. The hypothesis about all product assignments is
provided by induction in (8), not by this check.

[dummy.py](../experiments/overnight-identity-r2/dummy.py)
checks the table control, all three states of D⁺, both
subjects on a positive
one-occurrence example, and the annotation property on its
eighteen declaration states. It checks projection and
completion on the three states of the translated return
and a duplicating example with 21 states, 16 edges erasing
to real steps and 22 to equality. It follows just the first
six head steps of the C018 term and their twelve translated
steps. These checks do not prove reflection, nontermination
or the equivalence. Those arguments are informal.

**Next obstruction.** An occurrence test on the free variables
of a redex function is too coarse. To improve (6), one would
have to track which annotations matter for retyping. Here
the extra fields can be removed by (8), but the remaining
identity still has the original comparison from #137.

## 31. Allowing earlier types in the normal replacement

[Section 28](#28-replacing-a-nonnormal-declaration-by-a-normal-call)
kept a normal replacement whose every assignment reduced from
the original declaration. We can also use a replacement whose
principal assignment is **earlier** than the declaration.
One direction of the comparison needs control. This change
will let us pass a variable under a binder in §32, including
the example which failed (6) in §29.

### Statement

Assume Six and the mixed rules as in §27. Call the three rules
there G, also allowing a nonnormal ordinary base Γ as in §28.
Write Wₖ for [C075](../research/claims/C075.md). For an
ordinary m:T with T ordinarily sortable, consider the condition

    Γ ⊢G c:T,          c Wₖ m₀,           m ↠ m₀ .                (9)

This is an existential test on c and m₀. At level k the last
k variables can receive arbitrary substitutions. The earlier
ones can only be renamed. Use k=0 at the root. An arbitrary
reduction in place of Wₖ would miss the point. The ordinary
representatives of [C088](../research/claims/C088.md) already
give a reduction to any desired subject in a normal base.

Take **any R-valid** Γ in which each declaration x:A meets
(9) on *e→A:e* at level zero in its preceding prefix. This
includes (6) by reflexivity. In this context we have the
following conclusions.

1. If m:T meets (9) at zero then some reduct of m has an R
   assignment convertible to T which itself has an R sort.
2. If m:e meets (9) at zero and has first product e→N, then
   **N has an R-sorted reduct** in Γ.
3. Every ordinary judgment in Γ with normal subject and
   normal assignment holds in R, even at an unsorted
   literal sort. Here Γ need not be normal.

In particular a loss as in §24 from g:W, under Six, rules
out (9) on e→W:e. This one test on a declaration applies
to all later normal judgments, including proofs that use
the earlier type in stored formation premises.

### What happens at the first product

We need a detail about (9) for m:e with first product e→N.
By confluence c has a product reduct, so by standardization
it has a first product Πd:D.B. Project c W₀ m₀ against the
head path from c to this product. [C075 projection](../formal/FrontierResearch/PrefixCalls.lean)
gives

    Πd:D.B W₀ Q,             m₀ ↠ Q .

Since m ↠ Q and Q is a product, first-product factorization
at m gives Q = e→N′ with N ↠ N′. The bound d is unused in N′.
Each Wₖ path between products splits into a Wₖ path on
domains and a Wₖ₊₁ path on bodies. Indeed the product rule
is the only possibility in a round starting at a product.
Compose these splittings, then instantiate d at e. We get

    D ↠ e,             Z = B[e/d] W₀ N′,          N ↠ N′ .       (10)

In particular we allow B to use d. In D the expression Z has
a sort by product inversion and ordinary substitution. Here
e has type D by conversion, since D is sorted and D ↠ e.

For the declaration test take m=e→A, so N=A. For the
moment keep only (10) and the G derivation of c. If we
already have a normal context Θ representing the prefix
by the neutral substitution ρ of §28, we can apply §27
to cρ:e there. The ordinary substitution transports G,
as in §28. The identity consumer gives normal E:e over a
normal parameter list followed by Θ. Supplying the closed
normal parameters q exposes cρ by head steps. Its next
first product is Πd:Dρ.Bρ, since the original head steps
survive substitution. Thus a fresh head

    g:Π(parameters).ΠΘ.E

gives the normal spine g q Θ e with R assignment Zρ. Consume
the prefix as in §27 and lower Dρ to e without altering Bρ.
In any further valid extension **every** assignment reduces
from Zρ by first-product factorization. This is the only
assignment bound on the new image that we shall use.
Conversion in D permits the next declaration since Z ≡ A.
Repeat in order. No W₀ path through ρ was used. In general
ρ sends a variable to an application, which is not a
permitted renaming at level zero.

### The reverse direction with a changed assignment

The stronger invariant replacing (7) is as follows. Extend
the base by k ordinary local names, left as variables by ρ,
with corresponding declarations mapped literally and both
extensions R-valid. Write the extended contexts again as
Γ and Θ. Then

    Θ ⊢R bρ:U    implies    U = Vρ,    V Wₖ V′,    Γ ⊢R b:V′     (11)

for some V,V′. In particular a sort is unchanged. Use the
same injectivity and lifting of all raw reductions from
images as in (7). Induct on the R proof, again using the
presentation with lookup in valid contexts.

* At an old variable, lift the reduction Zρ ↠ U to Z ↠ V.
  The old path Z W₀ N′ weakens to level k. Project it
  against Z ↠ V to get V Wₖ V′ with N′ ↠ V′. Since the
  declaration reduces to N′, lookup and lowering suffice.
  A local variable or an axiom uses the identity path.
* At a reduction of the assignment lift its raw path and
  project the induction result against that path. Lower the
  recovered assignment to the projected endpoint.
* At product formation both sortings reflect at the original
  sorts. Use the recovered domain to extend the contexts for
  the second one. At introduction first obtain the domain
  sorting from formation, then reflect the body assignment
  as V Wₖ₊₁ V′. The original codomain premise now has subject
  Vρ, so it reflects to a sorting of V. C075 transfers **this
  very sort** to V′. Rebuild the product and introduce with
  V′. Congruence gives the required path of products. The
  induction uses the same subproofs as (7).
* At application the function's original assignment reads
  back to Πx:A.B because no variable image is a product.
  The argument's reads back to A by injectivity. By splitting
  we have new assignments Πx:L.C and M, with A Wₖ L, A Wₖ M
  and B Wₖ₊₁ C. Join L and M by ordinary reduction. Lower just
  the domain and the argument assignment to the join. For the
  original argument a, the new return is C[a/x]. Plugging a
  gives B[a/x] Wₖ C[a/x]. It need not be a variable.

These cases prove (11). In particular we needed no R sort
for Z as a declaration in the original base. Nor did we
replace the declared type in the annotations of the subject.

### Deducing the conclusions

For 1 use §27 on cρ and lift the subject reduction to c ↠ n.
Reflect the assignment by (11), reflect its sorting a second
time, and carry that sorting along the path in (11). The
assignment stays convertible to T by reflection of conversion.
Project c W₀ m₀ against c ↠ n. We obtain n W₀ v and m₀ ↠ v.
Use C075 once on the typing of n and again along the resulting
path on its sorted assignment. This proves 1.

For 2 apply (10) and the fresh head construction to c in the
whole context. Even without adding x:A to Γ, we have a normal
spine at Zρ in the normal extension of Θ by g. C103 gives it
a sorted assignment by ordinary sortability of Zρ. That
assignment reduces from Zρ. Remove the fresh g from its
sorting, lift the reduction to Z ↠ V and reflect the sorting
of Vρ by (11). Project (10) against this reduction. C075
retains the sort along the projected path from V, giving a
sorted reduct of N. We used the **first** product of m,
regardless of later reduction inside N.

For 3 apply C103 to the normal images. By (11) the assignment
returns along a reduction of a normal term, hence unchanged.

**Check.** Can the argument join in (11) be performed with
a Wₖ path on the result for every k? Lean 4.33.1 on stdin
accepted `parts31` for product splitting and `pass31` for
the application case with [the earlier library](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3).
Given R typings at F and Y and paths Πx:A.B Wₖ F and A Wₖ Y,
the result has an R assignment V with B[a/x] Wₖ V. The
axiom report for `pass31` lists `propext` and `Quot.sound`.
The full reflection and conclusions above are ordinary proofs.

## 32. Passing a bound variable to several normal pieces

There is a way to meet (9) even if **every** reduct fails
the syntactic condition of §28. We first give rules for
constructing the two paths in (9), then a looping example.
The comparison is with the earlier
[copy path of C103](../research/claims/C103.md#from-closed-supplies-to-open-normal-judgments)
and [repeated abstraction](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/5f18f8258853f017c37050d8ff03d2b901fdfe4a/notes/2026-12-15-applicative-generators.md#fifth-test-abstraction-repeated-at-arbitrary-depth).
The latter uses a final e argument to implement abstraction
over arbitrary data. Here we restrict the domain to control
the path all the way to a *specified reduct*. We use G
templates, without a bound on their number of variables.

### Rules

Continue to assume Six and the mixed rules. In an ordinarily
valid Γ with at least k variables, keep the same ordinary
typing and sortability requirements as in G.

* At any level k one can use all three G rules with (9) on
  the inputs at that same level. One can also take a subject
  having a reduct satisfying (9) at the same type.
* Suppose A:p is normal and typed in a **normal prefix** of
  Γ. This allows all normal A in a normal Γ, or closed normal
  A in any Γ. Suppose A does not use the last k variables of
  Γ. To meet (9) on λx:A.b at level k it suffices to meet
  (9) at level k+1 on the body b:B in Γ,x:A, where the
  product Πx:A.B forms in D. For Πx:A.b use the same rule
  with b:r for the indicated input sort r. Here require r
  and the resulting sort of the product to have axioms.
  This restriction comes from keeping the assignments
  sortable in G. There is no such extra assumption for
  the lambda beyond its ordinary formation premises.

The prefix hypothesis concerns A and its typing. It does
not require that all the body variables lie in this prefix.
At k=0 the restriction on the last k variables is empty.

For the first rule use the G witnesses, with ordinary
conversion at each later domain after earlier witnesses
are supplied. Every required domain has a sorting by
ordinary substitution. Congruence carries the paths on
the inputs to the resulting terms. At a template, weaken
each input's Wₖ path across any new binders above its
occurrence. This is allowed from k to k+j for j new
binders. The simultaneous substitution therefore gives
a path on the entire instance, even with unused or repeated
inputs. The subject side uses ordinary compatible reduction.
Conversion changes neither path.

### A copy with one extra argument

Here is the main step in the second rule. If Γ,x:A ⊢G t:T,
there is some u with

    Γ ⊢G λx:A.λd:e.u : Πx:A.e→T,        u Wₖ₊₁ t .             (12)

The fresh d is unused. The mixed rules give the displayed
product sort e, regardless of the sort of T.

We will use a normal representation of Γ. Keep its given
normal prefix literally, then represent each further
declaration in order by [C088 §3](../research/claims/C088.md#3-normal-representatives-of-ordinary-judgments)
at its prescribed sort. This gives Z,Γ′ with closed normal
parameters q for Z and Γ′(q) reducing to Γ. In this normal
context A is still the same normal term with its given
sorting, by weakening and C103. When using it as a
template in Γ, supply q and the variables of Γ in order.
They belong to G by normality and conversion. Independent
extensions of Z may be inserted before the local names.

Induct on the G derivation. A normal t uses the two literal
lambdas, which are normal. Conversion only changes the
assignment of the result by conversion. For a template take

    Δ = (yᵢ:Dᵢ)ᵢ,          Δ ⊢D L:C,          t = L[tᵢ/yᵢ]ᵢ .

Use (12) on each input tᵢ at its specialized declaration,
writing Uᵢ for λx:A.λd:e.uᵢ. Over Z,Γ′ introduce fresh
variables in order

    Hᵢ : Πx:A.e→Dᵢ[Hⱼ x e/yⱼ]ⱼ<ᵢ .

These declarations are normal. The substituted expressions
are variable-headed, so they introduce no redex. They have
the required ordinary types under x:A by successive
applications. The original Dᵢ sortings transfer by ordinary
substitution. The mixed rules give each new declaration
sort e. By the same argument

    λx:A.λd:e.L[Hᵢ x e/yᵢ]ᵢ

is a normal typed template with a sortable assignment.
Supply q, the variables of Γ and the Uᵢ, in order. The
comparisons hold since Uⱼ x e reduces to uⱼ and thence to
tⱼ. They need not hold with Hⱼ still generic. The result
has the required ordinary assignment by conversion.

At each occurrence of Uᵢ x e the copy contracts at the
domain A weakened past x and any intervening binders, then
at e. Both domains stay normal under the allowed maps.
For A this uses independence from the last k variables and
the shifts past the new binders. Thus both steps are allowed
by [Walk.contract](../formal/FrontierResearch/PrefixCalls.lean).
Follow with the weakened path on uᵢ. This proves (12) for
a template. For an application, represent the two formation
premises of the function's product over Z,Γ′,x:A as in
§27. Use the normal template f a with two further variables
at that product and its domain. Supply parameters, local
variables including x, and the two original operands.
The template argument just proved uses (12) only for these
inputs. Those are the normal case and the two smaller
derivations. This finishes the induction.

### Removing the extra argument

In the second rule let t:T be the G witness for b:T,
so t Wₖ₊₁ b₀ and b ↠ b₀. Obtain (12). For a lambda,
represent T at the actual codomain sort over Z,Γ′,x:A
by a normal T′ using C088. Use one more variable

    h:Πx:A.e→T′

and the normal template λx:A.h x e. The original formation
rule applies to A,T′ with the original input sorts. For
a product take T′ to be the literal input sort r and the
template Πx:A.h x e. Supply the normal parameters, local
variables and the result of (12) for h. Again the specialized
assignment suffices by conversion. At h x e the two copy
steps are allowed at level k+1, then u Wₖ₊₁ t Wₖ₊₁ b₀.
Putting this inside the desired binder proves the second
rule. The path ends with the **original** body reduct b₀.
Ordinary type comparison was only used to assemble the
G witness.

### Two separations

In ★ take P = ΠX:e.T₀⁺ from §29. The earlier
[operand calculation](../supplements/neutral-reflection/NeutralLoop.lean)
gives T₀ ↠ f a with f and a both normal. It uses thirteen
complete developments on the left operand and three on the
right. By §29,

    P ↠ ΠX:e.f⁺ a⁺ (λv:X.v) .

All three operands are normal in X:e. Ordinary generation
and subject reduction justify the two applications at the
required types. Their result meets (9) at level one by G.
The outer product now meets (9) at zero by the second rule.
So does e→P by the normal template e→Y with Y:e. Thus
this R-valid declaration passes §31 although **no** reduct
passes (6). The earlier unconditional handling of P alone
did not give the reflection conclusion for arbitrary
judgments in a context containing it.

There is a stricter test of the method on a predicate. Use
B,r,r′ from [C107](../research/claims/C107.md) and put

    W(z) = ΠF:(B→e). T₀⁺[F z/X]
    p    = λz:B. z e (λx:e.e→W(z)→x) e .

Use ★, or map the entire one-sort construction to e. These
terms have R types e in z:B and B→e in the empty context
respectively, by §29, exact substitution and the mixed rules.
The first product at r is e→L, and at r′ one can reduce to
e→I with

    L = W(r) → e,              I = W(r) → ((λv:e.v) e) .

Contract r′ inside W for the latter path. Both answers
already have R sort e. The interest of this example is
which hypotheses suffice. The same three normal operands
as above remain normal after replacing X by the neutral
F z. The enclosing binders for F, x and z all have closed
normal domains. The arrows with W(z) as domain are ordinary
instances of normal templates. The two rules therefore
give (9) for p and p r. By §31 the positive implication
under Six would need only the first product at r.

Nevertheless this is a **Hard** input in the sense of
[the earlier binder argument](2026-12-14-binder-capture.md#making-the-input-essential).
Here are the details of applying that argument with the new
body. Every reduct of W(r) has a redex under F whose
function mentions F. Indeed reductions lift through
X ↦ F r since r is normal and the image is neutral.
Use §29 before substitution. Thus W(r) has no Made reduct
by the same necessary condition as in §28, which does not
use typing. It follows also for I,L by their fixed domain.
Before substitution every nonnormal subterm of W(z)
mentions z, by the tag on the function of each redex.

Suppose p r = vσ witnessed RawCall. A variable head in v
could not expose a product. Hence v is an application whose
operator is a lambda. Replace every nonnormal image by a
fresh variable. This leaves r and the body under z intact.
Indeed every nonnormal piece there mentions z, so could
not come from an outside image, and the other pieces are
normal. Even if the outer domain changed, the first step
would still give the same body at r. A Made reduct of v
would give a Made reduct after replacement by closure under
Made substitution. By confluence and standardization that
reduct would expose a Made product below e→L. This uses
weak-head preservation of Made and first-product
factorization. Instantiating its return at e gives a Made
product whose domain is a reduct of W(r), a contradiction.
This also excludes a Made reduct of p r and of p, since
r is normal. The result covers some inputs missed even
by RawCall. It does not cover all Hard inputs.

### Checking the boundary

[bracket.py](../experiments/overnight-identity-r2/bracket.py)
takes X:e, w₀:Πx:X.Πg:(X→e).g x. In the template

    C:e, F:C→e, v:C, w:F v  ⊢  Πp:(F v→e).p w : e

supply X, λu:X.Πg:(X→e).g x, x and w₀ x under x:X.
The last comparison only holds after supplying the earlier
inputs. The function of the resulting redex mentions x.
The script checks the earlier assignment of a normal
replacement, the six copy contractions under Πx:X, the
two possible product outputs in a nonfunctional table,
and the open return path after applying a variable. The
old declaration cannot reduce back to the earlier assignment.

One more surrounding binder changes the test. With
z:ΠX:e.X→e compare

    λX:e.λx:X.(λv:X.z X v) x       and       λX:e.λx:X.z X x .

Both type in R. The script checks the single step and the
failure of stability at level two. In fact no W₀ path
between these lambdas exists. At the only redex X could
receive (λu:e.u) e, so retention fails. The return z X v
is neutral and uses v directly, excluding both the tree
and skip rules. Structural steps alone change nothing.
This only refutes unrestricted use of the copy step. The
endpoint itself is normal and passes (9) by reflexivity.
The open question is whether some different presentation
always suffices for a hidden product with dependent binders.

## 33. One context for several dependent calls

There is a different way around the level obstruction at the
end of §32 when **the binders are declarations**. Recover one
context for a finite list of calls. Open the context in order
before moving each declaration. Each move can now use W₀,
even when the whole product would require a higher level.
The same reduced declaration must work at all its uses.

Here the input declarations after substitution need only
ordinary formation. Neither R validity of this whole context
nor separately chosen R-valid reducts are premises. In
particular there is a conclusion about the **specific sort**
of each recovered declaration in a nonfunctional table.

### Quantifiers

Assume Six in Ω⁺. The following holds in **every** PTS,
without adding a rule to the resulting judgments. Separately
in ★, Six in ★ suffices for the same conclusion in ★.

* Let Γ and Δ be normal ordinarily valid contexts. Take an
  ordinary substitution σ from Δ into Γ whose images are G
  at the successively specialized declarations. G uses only
  the three rules of §27, interpreted in the input table.
* In Δ take a normal ordinary telescope of new names
  x₁:H₁,…,xₙ:Hₙ with specified formation sorts p₁,…,pₙ
  in their successive prefixes. In this context take any
  finite list of normal subjects mᵢ with ordinary types Tᵢ.
  The Tᵢ need not be normal. Keep the x's as variables
  when supplying σ.
* For each declaration give a path Hⱼσ W₀ Aⱼ in the prefix
  before that declaration. For each subject give a path
  mᵢσ W₀ bᵢ in the full context. Reflexive paths suffice
  where no change is requested. An ancestor of one of these
  endpoints can equally be the requested target, since the
  conclusion only asks for a reduct.

There are **one list** Aⱼ ↠ Uⱼ and terms bᵢ ↠ nᵢ with

    Γ,x₁:U₁,…,xⱼ₋₁:Uⱼ₋₁ ⊢R Uⱼ:pⱼ       for every j.            (13)

In Γ extended by that list, for each i we have

* nᵢ:s in R if Tᵢ is a literal sort s, including a sort
  without an axiom,
* nᵢ:Vᵢ and Vᵢ:tᵢ in R for some Vᵢ ≡ Tᵢσ and some tᵢ
  whenever Tᵢ is ordinarily sortable in the source.

For a sortable literal both follow from the first and its
axiom. Ordinary regularity covers all types. If the requested
context Γ,x₁:A₁,…,xₙ:Aₙ was already R-valid, all these
typings lift back to it by exact substitution. The variables take their
reduced declarations by lowering. If a requested subject is
normal, it stays unchanged.

### Forcing a sort without imposing functionality

First work with a finite input table. In the universal proof
adjoin a fresh sort f with f:f and both mixed rules at f on
that enlarged set. Call this table S. No old entry changes.
We have Six in S. Indeed tag S inside Ω⁺ as in
[C024](../research/claims/C024.md), use the normal judgment
condition of C103 there, and reflect R on the tag. This gives
that condition in S and hence Six there. In particular we can
use C088 to obtain normal representatives in S.

After this, add for each prescribed sort p fresh, distinct
sorts αₚ,cₚ,dₚ with **only** the new entries

    αₚ : cₚ          (f,cₚ,dₚ)          (p,dₚ,f) .

Include the literal query sorts among the prescribed ones.
For a term T of sort f in x:H, use the product

    Lₚ(x:H,T) = Πx:H. Π_:T. αₚ .

In D it forms at f when H:p. In **any** R sorting of any
reduct of this product in the last table, the reduced H
has sort p and the reduced T has sort f under that very
declaration. Invert twice. Only cₚ can classify αₚ, only
the middle rule accepts second input cₚ and only the last
accepts second input dₚ. This uses no axiom for p.

We shall apply §27 to an entire term of this last table
by **tagging it afresh** inside Ω⁺. The table with the
markers need not have all the mixed rules at f. The §27
argument uses the ambient fresh sort of Ω⁺. Reflect the
result on the tag **before** using the preceding inversion.
Any R assignment of a pure tagged subject in a pure tagged
context is pure tagged. This follows by the induction in
§30, including the formation premise at introduction.
Replacing the table by S and then by the original table
uses the same argument on the remaining old judgments.
In particular neither the auxiliary f nor any marker can
give a new assignment on old syntax. In the separate ★
proof use f=e and simply Lₑ(x:H,T) = Πx:H.T. Inversion
gives the two indicated sorts since there is only one.

### Constructing the normal expression

For an ordinary normal query m:T with T sortable, represent
T at the required sort by normal T′ over a normal parameter
list Z followed by the original normal context Δ,x₁,…,xₙ.
Use C088 in S with closed normal actuals q. Thus T′(q) ↠ T.
Make one normal term of sort f in this context by

    Q(m) = Πk:(ΠZ.((f→T′)→f)). k q (λd:f.m) .

This is the [C103 test for a sorted assignment](../research/claims/C103.md#from-closed-supplies-to-open-normal-judgments)
with a family over the unsupplied variables. It has an
ordinary sorting by the mixed rules and conversion. The
assignment of k q accepts f→T because the generic parameters
have been supplied. Normality follows from the variable
head, independently of reduction in that assignment.

For a literal query m:s instead use Lₛ(y:m,f) with y unused.
Combine the tests by arrows, ending in f. Enclose the result
from right to left in Lₚⱼ(xⱼ:Hⱼ,−) using the actual dependent
telescope. This whole expression is normal with ordinary sort
f in Δ. All occurrences of an xⱼ in later clauses are bound
by the **same** product. Normality here is before σ is supplied.

Instantiate by σ and apply §27 to rule 3, inside Ω⁺ as
explained above or in ★ directly. The type f is sortable.
Lower the returned assignment to f, and in the universal case
reflect on the tag. We have an R-sorted reduct of the whole
expression in Γ.

### Open before moving

Peel off the first L. By inversion we have H₁σ ↠ D, an R
sorting D:p₁, and an R sorting at f of a reduct of the entire
rest under x₁:D. Project H₁σ W₀ A₁ against this reduction.
It gives D W₀ U₁ with A₁ ↠ U₁. By [C075](../formal/FrontierResearch/PrefixCalls.lean)
we have U₁:p₁ in R. Use `Walk.move` on the rest. Its
assignment f cannot change, so its **subject stays exactly
as it was**, with x₁ now declared at U₁. Repeat on that
proof. There is no substitution of a value for x₁ as we
process H₂. Hence we can start at level zero again for H₂.
Iteration proves (13).

Invert the arrows and drop their unused variables. At a
literal query inversion gives the exact sorting of a
reduct of mσ. Otherwise inspect a sorted reduct of Q(m)σ.
The head k is still a variable. Every assigned input of
k q there reduces from f→T′(q)σ by the argument of §27,
even if parts of the declaration were first reduced.
Introduction at λd:f.m′ with mσ ↠ m′ gives a sorted
assignment V of m′ under d. Its product Πd:f.V and the required input share
a reduct.
Product injectivity gives V ≡ Tσ up to weakening.
Remove d and k from the typing and sorting. As in §3 the
assignment depends only on the subject's variables and
their declarations. Alternatively apply
[thinning](../formal/FrontierResearch/Thin.lean) first
to the subject and then to its assignment. The latter
avoids the removed variables by the first component of
`Thin.move`. Finally project mσ W₀ b against mσ ↠ m′ and
use C075 on the term and on its sorted assignment, as in
§31. A literal assignment is unchanged. These last moves
do not change the chosen declarations. Reflect the resulting
old R judgments to the initial table.

For arbitrary tables take the finite support of the given
proofs, including all G witnesses. An unsorted literal
needs no witness. Retain an ordinary sorting proof of a
type when requesting the second conclusion. The W paths
transfer to this finite support and to the tagged copies.
For clarity, a stable domain at a finite level cannot use
a substitutable variable. One may insert a term with a
distinct reduct for that variable, then reduce one occurrence.
For the remaining variables stability is equivalent to having
no distinct reduct, by lifting reductions through renamings.
This is invariant under injections of the occurring sorts.
All other steps of a round are structural, use substitution,
or reduce to a tree. With the initial identity map each
recursive image is obtained from the inputs to that round,
so no unlisted sorts are needed. Include the finite result
in the original table.

### Consequence at a hidden product

Take h as the last local name and include a finite list of
normal ordinary calls h aᵢ₁ … aᵢₖ in the source. Let the
specialized arguments omit h. They may contain redexes
after σ. Use identity subject paths and allow a change on
h's declaration as above. Compute the successive first
products from the target declaration A of h, substituting
the **unreduced** arguments at each stage. Suppose the
calls are nonempty and ordinarily typed. Then (13) chooses
one U below A at the prescribed sort such that the principal
returns computed even from **U** all have R-sorted reducts
in the same recovered prefix before h.

Indeed an application has a sortable type by ordinary
regularity with formation premises. Get the sorted assignment
of each recovered call. It reduces from the principal return
at U by variable inversion and first-product factorization,
also allowing reductions of the arguments. More precisely,
at each stage any reduced product factors through the
first product of the unreduced call type. Substitute the
unchanged argument there, then reduce its copies as needed.
Drop h from the sorting since the return omits h. The
returns at U are below the corresponding ones at A by the
same argument. In particular a final application to f in
the mixed setting reads a hidden product f→N without
allowing independent choices of U. Here f denotes the
distinguished sort of the **input** mixed system.

### Checks and limit

[shared.py](../experiments/overnight-identity-r2/shared.py)
uses the normal C107 operator r at a variable C. Over
X:e, z:X→e, x:X take h:e→C X z x and request h e and h X.
Supplying r gives three steps in the declaration before
e→z x. Their domains pass the local stability test. On
the same path under the entire prefix the last two fail it.
The script also enumerates the two rules around the marker
for three prescribed sorts, one without an axiom. There is
one possible combination in each case. Imposing the old
mixed rules again **after** introducing the markers gives
six combinations in the negative control.

Lean 4.33.1 accepted `pin33` on stdin with
[the earlier library](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3)
and reported only `propext` and `Quot.sound`. It assumes
that every axiom and two consecutive rules at the marker
force the two required input sorts. From an R-sorted reduct
of one L and H W₀ A it gives a reduct U of A with the
specified R sort and an R-sorted reduct of the rest at f
under U. It does not prove the general construction.

This test still needs a **common normal source** with the
controlled paths. In particular, if an unknown generic
return exposes a product only after supplying σ, it may
be impossible to write a further application to that
return in the generic context. Ordinary convertibility
after supplying σ alone does not justify that application.
The next question is whether the lost return can be forced
by a generic test even at such a late exposure.

## 34. Erasing one variable in a hidden product

**A reduction of the full question, with no Six hypothesis.**
At the fixed identity i:H of #137, consider two closed
normal functions differing only by a single leaf. Both
first products are already R-sorted. The question is
whether a common reduct has **any** R typing. Equivalently,
on these inputs, ask whether one can erase the last variable
from the first return and still have any R typing.

The point is that all extra calls used to represent an
ordinary judgment can be marked by **one** variable. The
following proof controls every way of erasing it, including
reductions under binders which §32 could not treat by W.
It does not transfer an R typing across those reductions.

### The exact test

Work in a specification with e:e and both mixed rules.
In Ω⁺ the result tests universal historical EP. In ★ it
tests only historical EP in ★. Use N proofs, projections
and upper actuals as in [§1](#1-question-assumptions-and-independent-check)
and [the fourth test of the earlier draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/3b4c94e5e1af2a0fe902f4e08a1de3230091144b/notes/2026-12-15-identity-self-loop.md).
Here are the premises.

* A closed normal telescope Z with N formation proofs, closed
  normal actuals q and an N judgment Z,u:e ⊢ M:e.
* Each qⱼ is λz:Cⱼ.z q₁ … qⱼ₋₁ with Cⱼ = ΠZ₍<ⱼ₎.Xⱼ
  and an N proof Xⱼ:e there. Its specialized declaration
  is convertible to Cⱼ → Xⱼ(q₍<ⱼ₎). It has an R assignment
  convertible to that declaration. The empty list is allowed.

Write

    H = ΠX:e.X→X                 i = λX:e.λx:X.x
    K = ΠZ.e→e                   B = λZ.λu:e.M
    D = K→e
    r₁ = λz:K.Πu:e.z q u         r₀ = λz:K.Πu:e.z q e
    g₁ = λp:H.p D r₁ B           g₀ = λp:H.p D r₀ B .

Set F = B q. The first products are

    g₁ i ⇀* Πu:e.F u             g₀ i ⇀* Πu:e.F e .             (14)

Restrict the test to inputs for which **F u has a reduct
omitting u**. This is a positive raw premise, witnessed by
a finite reduction. On those inputs ask either question.

1. Does some u-free reduct of F u have any R typing?
2. Do g₁ i and g₀ i have a common reduct with any R typing?

For 1 one can type the result in u:e or in the empty
context. For 2 use the empty context. **The two questions
agree pointwise. Each universal assertion is equivalent to
historical EP** in this specification. One can also require
R sort e throughout the answers when testing the universal
assertion. The proof below gives a stronger obstruction
in the negative direction. It gives a closed t:e in D
such that

    {u-free reducts of F u} = {all reducts of t}
    {common reducts in 2}   = {e→v | t ↠ v} .                  (15)

No reduct of t has any R type. In particular any failure
gives two witnesses at the same fixed vertex of §1.
The construction does not exhibit a failing t.

### Why the positive premises and the equivalence at an input hold

K,D,B have their indicated N proofs, with K,D of sort e.
Each q is upper by the prefix argument of §1. Hence F:e→e
in R by the domain joins there. The two r have R type D by
the same joins under z and u. They are normal. For their
upper test at a lower input z′, use z′ on the upper list q
followed by the variable u or by e. Both last arguments
are upper. A request on the product in (14) with z′ in
place of B still has domain e. Answer its body under u:e
by this list test, and reform at e. The empty test of r
uses the normal R introduction. The functions g have R
type H→e and are upper by applying their lower input to
the three upper arguments D,r,B, as in §1.

The four steps in (14) go through i D r B, then
(λz:D.z) r B, then r B. Before reaching the product
there is just one redex at every step since all pieces
are normal. Each of these stages has R sort e, including
the first products. No common reduct can precede the
first products. Otherwise the unique remaining steps
would produce identical first products, whereas the two
literal last arguments are different. A common product
has u-free body since it descends from the right side.
Conversely every u-free reduct v of F u is also a reduct
of F e by substitution. This proves the correspondence
of the raw endpoints.

Invert any R typing of e→v and remove the unused variable
to get an R typing of v. In the reverse direction v has
ordinary type e by ordinary subject reduction at F e.
[Any R type then supplies an R sort](../formal/FrontierResearch/ProductHead.lean#L51-L58).
Form e→v by the mixed rules. This proves pointwise
equivalence. EP itself gives the literal R sort e at v,
as required for the forward implication.

### A raw projection that remembers the last argument

Fix a free variable u. Write m ▷ t for the least relation
with the following rules.

* Match each variable and sort to itself. Use matching
  applications, lambdas and products, including the
  annotations, recursively. Bind fresh variables.
* If f ⇀* λd:A.b and b[u/d] ▷ t, allow **f u ▷ t**.

The second rule uses a weak-head path. It does not require
that d be unused, or any typing. The right side can still
mention u. Every path gives m ↠ t by induction. Substitution
of related arguments for a different variable preserves
the relation, fixing u. In the last rule the head steps
survive substitution and the final argument is still u.

Let ⇒ be one parallel beta round, allowing identity and
the structural alternative at a redex. The key square is

    m ▷ t,   m ⇒ m′    imply    t ⇒ t′,   m′ ▷ t′   for some t′.

For a single head step f ⇀ g and parallel f ⇒ f′ we
have g ⇒ f′ or f′ ⇀ h with g ⇒ h. At a root step
this follows by parallel substitution, according as
the other side contracts or keeps the call. Under more
arguments propagate that alternative through the function
and keep the simultaneous argument changes. This is the
[weak-head square](../formal/FrontierResearch/WeakHead.lean#L118-L134)
retaining the one parallel round before passing to its
transitive closure. Iterate on a finite head path. Thus
f ⇀* λd:A.b and f ⇒ f′ give f′ ⇀* λd:A′.b′ with b ⇒ b′.

Now induct on ▷. Structural cases use the induction
hypotheses. At an application contracting its head lambda,
the related function must be a lambda too. Apply induction
to its body and the argument and use related substitution.
For the extra rule on f u, a structural round gives f′ u.
Use the head-path square just proved, followed by induction
on b[u/d] ⇒ b′[u/d]. If the round contracts f u, its
operator was already a lambda. The path to that lambda
had length zero, and the same induction gives the result
directly. This proves the square.

Iterate over compatible reduction. If v ▷ w and v no
longer contains u, only structural rules were possible,
so v = w. In particular

    m ▷ t,     m ↠ v,     u absent in v     imply     t ↠ v .   (16)

For closed t this gives equality of the two sets in the
first line of (15). Ordinary confluence alone would only
put a further reduct of v below t.

### Marking the conversion steps

Assume historical EP fails. Take [C109's ordinary loss](../research/claims/C109.md#theorem)
in an R-valid context Γ. Close its n:e as t = ΠΓ.n:e.
No reduct of t has any R type. In the nonempty case
invert the reduced products and transfer the last typing
back to Γ by exact substitution at the reduced declarations.
This would type a reduct of n. The empty case is immediate.

Use the construction in §1 to represent this ordinary
sorting. We detail the extra invariant since an arbitrary
representative reducing to t would not suffice. In each
ordinary subproblem Δ ⊢ m:T keep generic parameters Z with
closed actuals q as in §1. Insert u:e as **the first local**
before the represented Δ′. The source syntax is weakened
past u. Use the usual N judgment of the representative
m′:T′ in Z,u:e,Δ′, with T′(q) ↠ T and declarations
reducing to the original ones. In addition require

    m′(q) ▷ m

with the same free u throughout. Only the subject needs
this stronger relation. Parameters added later are still
inserted before all the locals. Let Λ denote u:e,Δ′.

In a cast from m′:X′ to Y′ form exactly the old types

    X = ΠΛ.e→X′          Y = ΠΛ.e→Y′          C = ΠZ.X .

These have the same N sortings at e as before. For the
parameter c:C→Y the assigned actual is λz:C.z q. The
only new instruction for the **subject** of the cast is

    c (λZ.λΛ.λd:e.m′) Λ u .                                    (17)

The last argument used to be e. The Λ outside parentheses
supplies the local variables in order, including u once
before the last argument. The dummy d does not occur in
m′ or X′. Therefore the generic N typing at Y′ is unchanged.
After supplying the old q and the new actual, the function
part before the last u reaches λd:e.m′(q) **by head steps**.
Even the extra local is copied from u to itself. The last
rule of ▷ now gives the required invariant for (17).
Inner copies may contain many other marks.

At a sort or variable take the unchanged subject. Use
weakening without changing u. For a product combine the
two represented fields, casting at their indicated sorts
as needed. Do the same for the annotation and body at a
lambda, using the represented codomain for the body's
cast. These structural clauses retain the relation under
each fresh binder. At application cast both operands to the
represented product and domain. The neutral argument makes
the generic return normal by neutral substitution. The
two subject relations combine by the application rule.
At conversion use (17) again. A required literal type is
handled as in [C088 §3](../research/claims/C088.md#3-normal-representatives-of-ordinary-judgments).
A literal sort without an outgoing axiom cannot be
convertible to an ordinarily sorted type. The new final
argument u changes neither the sort choices nor any
condition for constructing a cast. This proves the
invariant whenever all required actuals can be supplied.

There is a second possible outcome, exactly as in §1.
At each cast take the **old** list and ask whether X(q)
has any R-typable reduct. On success use the sorted product
reduct V to introduce λz:C.z q at C→V by lowering the
body assignment X(q). Its required declaration is
convertible by the cast comparison. On failure stop the
construction there. Replace t by the closed ordinary
X(q):e, with no R-typable reduct by that failure. Take M
to be the old generic X, weakened under a **fresh** u:e.
The previous local u is already bound inside X. We now
have M(q,u) ▷ t by reflexive structural matching. The old
parameter list suffices. This alternative uses no actual
whose R typing was still being tested.

In either case Z,u:e ⊢ M:e in N with the required actuals
and M(q,u) ▷ t for closed lost t. In (14), F reaches
λu:e.M(q,u) by the head steps supplying Z. One use of the
last rule gives F u ▷ t. This proves (15) and the reverse
implication without assuming Six.

### Relation to the self-loop and simultaneous requests

Both g₁ i and g₀ i reach e→t. This product itself has
ordinary type e by ordinary formation or subject reduction.
At that literal target both historical endings require
R sort e, since e has no proper reduct. In fact no reduct
of the product has **any** R type by inversion and the
loss of t. Hence neither application handles e. The upper
test of §1 applies to both functions at (∅,i,H).
Conversely, given EP the ordinary judgment at the erased
endpoint forces the required R sort there. The
[printed question](../research/claims/C001.md) is separate.

This also shows a limit on trying to strengthen §33.
One may ask for a single reduced context working for
several terms. Asking for **one common typed reduct of
two convertible subjects** instead already tests all of
historical EP, even with the same fixed identity input and
just the one leaf changed. Both subjects are applications
of two normal terms and have the same literal R sort.
Compare the [earlier common reduct test](../research/claims/C066.md)
and [closed pair](2026-12-14-short-context.md#the-two-closed-tests).
Here the common endpoints are determined by erasing one
free variable under the first product. We do not require
the two applications to be one-step reducts of a shared
parent.

### Checks

**Raw lemma only.** Lean 4.33.1 on stdin with the earlier
[imported library](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3)
accepted `TagProbe.clear34` with `propext` and `Quot.sound`
and no other reported axioms. It proves (16) at every
de Bruijn index k in arbitrary raw syntax, increasing k
in binder bodies. Its proof includes the parallel square,
related substitution and the head-path square. This
does not check N typing, the upper proof, the cast
construction or the equivalence in Lean.

[marked.py](../experiments/overnight-identity-r2/marked.py)
uses two projection parameters. A closed payload
(λx:e.Πy:x.x) e duplicates its argument. A second one
discards it. The marked variable occurs once in the first
product and can occur four times later. For the duplicating
case there are 81 reducts of each whole call, with exactly
two common reducts, the two predicted by (15). For the
discarding case the counts are 51 and 50 with the same
two-endpoint property. The script checks both R typings,
the four forced steps, the first products and the full
finite sets. In a negative control put a mark only on the
outside and use e in the two internal copies. There are
then **36** common reducts, so tracing just the last written
argument without (17) does not justify (15).

**What remains.** Given the positive erasure premise,
find one R-typable u-free reduct of F u, or produce concrete
data excluding all of them. A counterexample would have to
lose the ability to type **every** route that erases u.
The first product itself always succeeds.

## 35. A marker in one fixed declaration

The input of §34 may duplicate its marker many times.
Here is a different test of historical EP where **every
reduct has at most one occurrence**. It is directly a test
of the five-node lambda in §7's change of context. The
operator of the hidden product need not be normal. This
last distinction matters when comparing with §34.

Work again with e:e and both mixed rules. Use Ω⁺ for
the universal question and ★ separately for EP in ★.
Take [C106](../research/claims/C106.md)'s J, J′, D, D₀
and actual a, writing J[t] with a hole under the binders.

    J[t] = ΠX:e.ΠF:X→e.Πx:X.F t
    J = J[x]          J′ = J[(λv:X.v) x]
    D = J→J′          D₀ = J→J         a = λs:J.s

In u:e use the following fixed types and closed term.

    L(u) = J → J[((λv:X.λw:e.v) x) u]
    L₁(u) = J → J[(λw:e.x) u]
    j = (λr:D.r) a .

L(u) → L₁(u) → D₀ is the entire reduction graph. The
first step uses x at its exact type X. Only the second
step discards u. Each declaration has R sort e by direct
formation. We have a:D₀ and j:D in R. In the latter
derivation reduce the input alone of D→D to D₀.
The step j → a is fixed, closed, and independent of
every term to be tested.

### The test

Vary only b(h), with no other free variable. Require
the following two R proofs.

    h:D ⊢R b(h):e             u:e,h:L(u) ⊢R b(h):e .

It suffices to allow **one occurrence of h**. Define

    V(u) = (λh:L(u). e→b(h)) j       T = e→b(j)
    W(u) = (λh:L(u). e→b(h)) a       N = b(a) .

Both declarations have R sort e. At the final application
lower both inputs to D₀, keeping the common result e.
The step V(u) → W(u) contracts j, away from u. The
first products by head reduction are T and e→N,
respectively. We have T:e in R by exact substitution
for h:D. In particular V(u) has a **typed** u-free reduct
after one step. W(u) has a u-free reduct after one step,
and it has ordinary sort e. Neither root supplies a
marker to b. While the root survives, u can occur only
in the displayed annotation, hence at most once.

**Pointwise equivalence.** For every such b, the
following are equivalent.

1. Some reduct of N has any R type in the empty context.
2. Some u-free reduct of W(u) has any R type in u:e.
3. In u:e,y:W(u), the term λd:e.y e has any R type.
4. The ordinary judgment u:e,y:W(u) ⊢ λd:e.y e : T
   has a historical ending.

The same lambda has R type T in u:e,y:V(u), by exposing
the first product and using T's sorting. This gives the
ordinary judgment in 4 by ordinary context conversion.
In fact y e still has R type N on the W side. Thus §7
tests precisely whether this return can be sorted. The
variable and application are successful on both sides.

**Proof.** By ordinary subject reduction N and each of
its reducts have ordinary sort e. So in 1 any R typing
gives an R sort s by [someSort](../formal/FrontierResearch/ProductHead.lean#L51-L58).
For such a reduct n, form e→n by (e,s,e). This proves 2
and licenses the new lambda at e→n. Now T ↠ e→n
since j → a. T has R sort e even in this context.
Thus the sort premise of the historical final expansion
in 4 is available. Either permitted ending in 4 gives 3.

From 3 invert the introduction including its formation
proof. Every assignment to y e reduces from N by
[C068](../research/claims/C068.md#which-product-is-relevant).
The formation proof sorts such an assignment. Remove
the unused declarations d,y,u by [strengthening for
reducts](../formal/FrontierResearch/Thin.lean#L116-L128).
This gives 1.

For 2 it is important to include the route **retaining**
the application. Here is the general argument. Suppose

    (λh:A.c) q ↠ n                 Γ ⊢R n:U .

Assume for every retained decomposition
n = (λh:A′.c′) q′ with A ↠ A′ and q ↠ q′ that
Γ ⊢R q′:A′ **exactly**. Then c[q/h] has a reduct with
R type U, either n itself or the result of one root
contraction on n. Indeed, if the root was contracted,
all steps before that contraction on c and q can also
be made after substitution. In the retained case
application and lambda inversion give c′:B in R under
h:A′ and B[q′/h] ↠ U. Use the exact hypothesis, substitute
and lower the resulting assignment to U. Again c′[q′/h]
reduces from c[q/h]. No subject reduction in R was
assumed.

For W(u) every such A′ must equal D₀ by the three-state
graph and absence of u. Also q′ = a by normality, with
the required R type. Hence a reduct of e→N has R type U.
Invert the product and strengthen as above to get 1.
This proves the equivalence. It also shows that in 2
one can require the **literal R sort e** by the proof of
1 ⇒ 2.

### Why the two open proofs do not weaken the question

Assume EP fails. Use the frame and loss in
[C106](../research/claims/C106.md#how-a-failed-change-reaches-these-exact-types).
They supply closed A,Y of R sort e with A ≡ Y and
x:A ⊢R C:t with no R-sorted reduct of C under x:Y.
Write

    F = λx:A.e→C             m(h) = λs:J.λz:Y.λd:e.h s A F z e
    p = (λv:A.v) z           pᵤ = ((λv:A.λw:e.v) z) u
    B(q) = Πs:J.Πz:Y.e→C[q/x]
    b(h) = Πk:((e→B(p))→e). k (λd:e.m(h)) .

In B the z in q is bound. Keep **p** in the written
checker for both proofs. The first proof and loss of
all R sorts for all reducts of b(a) are exactly
[C106's unary construction](../formal/FrontierResearch/FixedPredicateOnce.lean).
Since each such reduct has ordinary sort e, someSort
excludes every R type. Hence 1 fails.

For the second proof give pᵤ type A. Reduce the input
of A→e→A and the assignment of z to a join of A,Y,
retaining e→A as the output. Then apply to u. This
gives C[pᵤ/x]:t by exact substitution and B(pᵤ):e
by the mixed rules. The prefix h s A F z has assignment
F pᵤ, reducing to e→C[pᵤ/x]. Thus m(h):B(pᵤ) in R.
The dummy lambda has type e→B(pᵤ). This and k's domain
e→B(p) reduce to e→B(z). Lower **only** the input
on k's side. No sorting of B(z) is needed. This proves
the second sorting of the exact b. In particular all the
difference in this proof is in assignments and their
sortings. The checker itself mentions h once and omits u.

Conversely EP gives 4 on every input, or gives the
literal R sort e at the ordinary N:e since no final
expansion can start from a different type there. This
and the construction prove the claimed reduction in
the two settings above. The [printed rule](../research/claims/C001.md)
is separate.

### Why two steps in the declaration matter

**One-step bound.** In any PTS, let Γ,u:U ⊢R A:s.
Suppose u occurs in A, A has just one redex including
annotations, and contracting it makes A u-free. Then
that redex has an unused parameter. In particular its
contraction is allowed by [C074](../research/claims/C074.md).
Thus in the test above, if L(u) is replaced by such a
declaration of sort e reducing to D₀, the answer is
always positive. Transfer the second proof of b to
h:D₀ by C074, retaining sort e. Substitute a and
remove u.

To prove the bound, write the redex (λv:P.r) t with
fresh v. If v occurs free in r, erasure requires that
both r and t omit u. Then u occurs in P alone. All
binders on the path to the redex whose scope contains
it have u-free domains. Their declarations, and Γ,
are stable in the sense of §3. Invert along this path
to an R typing of the redex, using the body of each
enclosing lambda at its actual declaration. Application
and introduction inversion give an R assignment of t
below P. This assignment omits u by §3, since t uses
only stable variables. But P is normal by the single
redex hypothesis. This is a contradiction.

For L(u) the **second** step is of the safe kind. In
the failure construction even a sorting of a reduct
of b under h:L₁(u) would give one under h:D₀ by C074.
Substitute a and remove u to contradict failure of 1.
Thus the difficulty is already at the **first** step,
where x is passed at exactly X. The variable u has
not yet disappeared. The bound concerns the annotation,
not the number of redexes in b or the whole application.

### Checks and remaining question

Lean 4.33.1 on stdin with [the earlier library](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3)
accepted `keep35` with exactly `propext` and `Quot.sound`
reported. It checks the general retained-or-contracted
argument at **the same U**, assuming exact typing of
each retained argument at its written domain. This
does not certify the marker construction or EP.

[one.py](../experiments/overnight-identity-r2/one.py)
uses C(x) = x e, first with A = Y = e→e, then with
A = ((λw:e.w) e)→e and Y = (λw:e.w→e) e. The latter
domains meet only after reductions on both sides.
It checks selected R proofs, both first products and
all u-free reducts of W in these finite examples.
There are 2 retained and 4 contracted in the first
case, 48 and 96 in the second. All retained roots
contract into the predicted set. It also checks the
alternative j with L(e) in place of D. In general that
alternative needs only the second open proof, by exact
substitution u := e. Neither finite case is a loss.

**Next test.** Can an R proof with the second open
premise be transported through the first declaration
step by using the fact that b omits u? A positive
answer allowing even one R-sorted reduct suffices.
For the displayed checker one must handle the return
C[pᵤ/x]. After that step the return contains
(λw:e.z) u, which no longer has the old assignment A
merely by joining the domains.

## 36. A product first visible after supplying earlier arguments

This gives a positive test at the first possible failure
in §7. In §33 the entire call had to type in one normal
source context. Here **none of its applications need to
type there**. We reconstruct a source separately when
each product becomes visible. The result applies to the
original, unreduced argument list. It leaves a different
issue when the operator itself needs a choice of
introduction codomain to serve several successive calls.

### Conditions

Assume Six in Ω⁺ for the following assertions in every
specification. Separately Six in ★ suffices in ★. Use the
G rules from §27 in the input table, first in a normal
ordinarily valid Γ. Give an ordinary type T, meaning an
expression with an ordinary sort, the following data.

* Give H of sort p by G, or H = Lσ where Δ is normal,
  L normal with Δ ⊢D L:p and σ an ordinary list of G
  inputs for Δ in Γ. As in §33 the latter alternative
  includes p without an axiom.
* Give H W₀ T₀ and T ↠ T₀. Here and below W is
  [C075](../research/claims/C075.md).

Call these **data for T at p**. T need not have R sort p,
or even D sort p. It has some ordinary sort, and H, the
earlier representative, has ordinary sort p.

For each actual argument a of an ordinary product with
domain C give **(9)** at zero, namely a term g in G
ordinarily of type C, with g W₀ c and a ↠ c. We require
the ordinary a:C too. A G argument itself suffices. In
general the order matters. We do not require that a
reduce to g or that a can be assigned the type C in R.

Starting at T, repeatedly take the first product by head
steps, substitute the **written** next argument in the
codomain and continue. Call the resulting types the
principal returns from T. Assume these ordinary calls are
legal. Converting a chosen product in D to the first one
uses ordinary generation, confluence and product
injectivity. The returned types have ordinary sorts by
ordinary substitution. This is a computation in types
and does not evaluate the function being called.

### Results

1. **Any finite length.** Every principal return has data
   at some sort, hence a reduct with an R sort. This
   includes the empty list. For each nonempty prefix,
   suppose f:T in R and the actuals have R assignments
   convertible to the domains as used. Then the exact
   written application has an R assignment which itself
   has an R sort, in the conversion class of that return.
   We may take the same f:T at the start of each such
   proof. There is no assumption that f is in G.
2. **One common product.** For finitely many possible
   first arguments aᵢ, choose **one** product
   T ↠ U = Πx:X.Y with Γ ⊢R U:p such that every Y[aᵢ/x]
   has an R-sorted reduct. This conclusion requires a
   product exposure of T, but no R assignment of an
   operator or of its arguments. In particular it works
   when the arguments have different reduction paths
   even before the first comparison.
3. **An introduction followed by a call.** Take T = Πx:A.B.
   Suppose Γ ⊢R A:e and Γ,x:A ⊢R m:B. Assume (e,q,e)
   for every q. With the arguments of 2 also R-typed at
   assignments convertible to A, we obtain a single
   introduction of λx:A.m at a sorted product below T,
   and R typings of **all** (λx:A.m) aᵢ with sorted
   assignments using this same introduction. Neither m
   nor these applications need be normal. We have not
   assumed B R-sorted or the aᵢ typable at A in R.

### Proof of 1

First, data for T at p give an R-sorted reduct **at p**.
For H = Lσ use the literal query of §33 with no new
declarations and the path H W₀ T₀. For H in G it
suffices to find the R sorting of some reduct of H at p,
then project H W₀ T₀ against this reduction and transfer
the sorting by C075. Rule 1 or 3 at the root gives the
literal query directly when the ordinary template has
the indicated literal assignment. Here is a uniform
argument including rule 2 and conversions. For a finite
table tag it in Ω⁺ as in §33 and use §27 on H:p,
whose assignment p is sortable by the definition of G.
Lower the returned assignment to p, then reflect on
the tag. Use the finite support argument of §33 for an
arbitrary table. In ★ apply §27 directly.

Now suppose

    H ⇀* Πx:A.B             T ⇀* Πx:C.D
    H W₀ T₀                 T ↠ T₀
    g W₀ c                  a ↠ c .

Given the second head path, the first exists by
confluence and head standardization. Project the first
walk against the first head path. Its result starts at
a product, so by splitting walks and factoring the
product reduct on T's side we get

    A W₀ X     C ↠ X        B W₁ Y     D ↠ Y .

In particular g can be assigned A by ordinary conversion.
The following two paths are the key step.

    B[g/x] W₀ Y[g/x] W₀ Y[c/x]              D[a/x] ↠ Y[c/x] .   (18)

The first walk plugs g into a level-one walk. The
second substitutes g W₀ c at each occurrence in Y,
weakening the path under binders. In particular no
condition on the number or uses of x is implicit.

We still need an earlier **typed** representative for
(18). The first product of H is a literal instance

    (Πx:A*.B*)σ,         Δ ⊢D Πx:A*.B* : p

of a **normal** product in normal Δ with G inputs σ.
For H in G, §28 preserves membership at p through
the head steps. Invert the last rule on this product.
An application rule is impossible. A normal product
uses the identity substitution. At a template, chase
a variable template into the smaller proof of its image,
otherwise its root must already be a product. By
ordinary generation before specializing, this product
has a literal formation sort, necessarily p by
conversion of sorts. If the starting H = Lσ has type p
with no axiom for p, the generic L cannot be a
variable or application. Either would force an axiom
by generation and ordinary subject reduction on the
sorted declaration or instantiated codomain. Nor can
L be a lambda at a sort, or a sort exposing a product.
Thus in this case the product is already explicit.
When p has an axiom, H = Lσ is in G as before.

By formation Δ,x:A* ⊢D B*:q for some q. Append g to
σ. Its G typing at A*σ uses conversion **after** σ.
Now B[g/x] = B*(σ,g) supplies exactly the template
alternative at q, even if q itself lacks an axiom.
Together with (18) this proves the induction step.
The next product may be hidden until this very g
arrives. No generic application using that next
product was assumed.

For a real operator f:T, lower T to its first product.
Join its domain with the actual R assignment of a.
Lower the domain alone and the argument assignment
to that join. R application gives precisely D[a/x].
Iterate without changing that return until the next
product is needed. At any selected endpoint lower to
the sorted reduct just proved. The sort name on this
reduct need not be the original ordinary one.

### Proofs of 2 and 3

For 2 use just the first product of H as represented
above. Extend Δ by variables zᵢ:A*, one for each gᵢ.
Supply them with gᵢ after σ. In §33 now take one
local name h:Πx:A*.B* at p and the normal queries h zᵢ.
The path on the declaration ends at Πx:X.Y above,
a reduct of T. Use h gᵢ W₀ h cᵢ on each subject.

This gives one U below that product of R sort p
and, under h:U, an R-typed reduct of each h cᵢ with
a sorted assignment. Write U = Πx:X′.Y′. Each reduct
is h vᵢ with aᵢ ↠ cᵢ ↠ vᵢ. By inversion every
assignment there reduces from Y′[vᵢ/x], hence from
Y′[aᵢ/x]. Drop h from its sorting by strengthening
on reducts. This is 2, renaming X′,Y′ to X,Y.
Starting with the original H as a generic declaration
and writing h zᵢ before its product was available
would not justify the proof.

For 3, U is below Πx:A.B. Invert its sorting to get
Y:q in R under x:X. Give x:A the assignment X by
lowering, since A ↠ X. Exact substitution gives Y:q
under x:A. Since B ↠ Y we have m:Y there. Form
Πx:A.Y by (e,q,e) and introduce once. At each
application use a join of A and the argument's
assignment, retaining Y. Lower Y[aᵢ/x] separately to
the sorted result of 2. A possible mismatch between
the sort of X and that of A does not enter the proof.

### Applying the test to §7

Work now in Ω⁺, or separately in ★. In the new
R-valid context of a proposed first stuck introduction
λd:e.h a₁ … aₙ, include d in the context. Suppose
**each** declaration j:L there meets (9) on e→L:e
at level zero in its preceding prefix. The context need
not be normal. Suppose each argument meets (9) at
zero at the appropriate ordinary domain, using G in
this possibly nonnormal base as in §28. Then under
Six this introduction **cannot be the first failure**.

Indeed, use the normal context Θ and neutral map ρ of
§31. Each G proof transports as in §28. Its normal
leaves remain normal. The walks transport too by
[C077](../research/claims/C077.md#lifting-through-the-path-rules)
since these variable images are normal and neutral.
In Θ start 1 with the data for e→Lρ, where h:L,
weakening across any later declarations. Use e as a
first extra argument. This puts us exactly at Lρ.
Then use the images of the aᵢ. Thus a reduct of the
principal return in Θ has an R sort. The principal
return here is the ρ image of the original one since
head steps survive substitution and product heads
persist. Lift its reduction and reflect its sorting
by (11). At a sort the walk on the assignment can
only be reflexive. This gets a sorted reduct back in
the actual context, without any transformation of
the written aᵢ.

At a first failure the argument derivations already
give R types compatible with their new domains. The
variable assignment and successive joins therefore
give the exact principal return. Lower it to the
sorted reduct just recovered. Introduce by the mixed
rule. This new codomain is convertible to the old
one by variable generation and ordinary product
injectivity, without uniqueness of sorts for arbitrary
terms. Join **after** introduction to obtain a weak
answer in the sense of §8. This finishes the argument,
also when the list is empty.

### Controls and scope

In the one-sort fragment put

    K = e→e               A = (λq:e.q→e) e
    P = ΠX:e.(X→e)→e     p = λX:e.λF:X→e.Πx:X.F x
    F = λk:K.Πy:e.k y
    z : ΠX:e.ΠG:X→e.Πr:P.r X G .

Then z A F p has assignment T = p A F. Use as first
arguments λv:e.Πw:e.v and λv:e.Πw:e.w. Both have
assignment K. Neither can take A itself in R since
a lambda assignment must be a product. A common U
is Πx:K.Πy:e.x y. Before supplying p the declaration
r X G exposes no product. Even after the first product
is represented by Πx:X.G x, the next one cannot be
exposed at G x. [late.py](../experiments/overnight-identity-r2/late.py)
checks these facts on the syntax and positive typings.
The lists continued by K,e,e and e,K,e take 2,1,1,0
head steps at the respective products. It also checks
the paths when each earlier argument has an additional
redex at e. This example happens to admit the very
same U through **both entire lists**.

Lean 4.33.1 on stdin with [the earlier library](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3)
accepted `Probe.late36`, with only `propext` and
`Quot.sound` reported. It checks the raw claim (18)
and the domain comparison, assuming the two head
paths, both walks and both ordinary reductions.
It does not check the G argument, the simultaneous
choice or Six.

**Remaining distinction.** Part 1 keeps the original
T to handle every later product. Part 2 may replace
T by a smaller R-sorted U. For a second argument the
return from U may already be below the point used
in 1. Its new reduct need not come with data of its
own. If T itself has the required R sort, one may
of course use T for the separate computations.
The question left here is whether one **sorted**
choice can serve all later uses when T is only
ordinarily sorted. More generally the §7 argument
still needs the declaration and argument hypotheses
and the open assumption Six.

## 37. Keeping the instance itself

The question at the end of §36 has a positive answer
when the **inputs used to present the type** meet the
two conditions below. In particular in ★ this includes
the entire sequence of projection arguments of §1, with
agreement required only after the earlier inputs arrive.
The reason is that we can keep the unreduced instance
of a normal expression, even if it is no longer normal.

### A sufficient test at the original lambdas

Use Six in Ω⁺ with the mixed rules at e, or Six in ★
with e = ★. Let Γ be R-valid with (9) at zero on e→A:e
for each declaration A in its prefix. A normal R-valid
Γ suffices. Let Δ be normal, Δ ⊢D L:T with L normal
and σ:Δ → Γ an ordinary substitution in the notation
of §27. Require the following of its inputs.

* Each a = σ(j) has an R assignment D convertible
  to its specialized declaration and meets (9) at
  zero there. In particular a need not be normal.
* For a head j of a body **λx:A.j b₁ … bₙ** in L,
  including n = 0, require in addition that **e→D:e**
  meets (9) at zero in Γ. Count the written lambdas
  also in annotations. This condition is only on
  supplied heads. A different D may be used at
  different sites.

In the ordinary typing of L require that each written
lambda domain can use a sort p for which **every** q
admits a rule (p,q,r) for some r. It is enough that
p = e. There is no such restriction on product domains.

Then **Γ ⊢R Lσ:U with U ≡ Tσ**. In particular this
is the exact requested judgment at a literal sort.
For a sorted assignment of the entire expression
when T is sortable, also check the second condition
at its own head if L is a variable spine.

**Proof.** Keep the locally bound variables as variables.
Every ordinary normal subterm at a sortable assignment
meets (9) after substitution in the respective prefix.
Indeed, replace the inputs by their G witnesses in
order. The comparisons of types hold by conversion
after substituting the earlier witnesses. Use the
same normal template on this list and on the original
one. The walks to the common instance follow by
structural congruence, weakening each W₀ through the
binders above its occurrence, as in §32. The other
paths use ordinary reduction. A new variable is a
normal G input in the extended base. For a local
declaration A use the normal template e→A:e, even
when the sort of A itself has no axiom. This supplies
the required declaration condition in each prefix.

Induct by ordinary generation on the normal subject.
A product requires its two exact sorts. Recover the
first before extending the context for the second.
A sort uses the indicated axiom. At a variable spine,
apply induction to the arguments. Join domains and
keep the instantiated returns as in §36. The return
is convertible to the ordinary one by generation
at the original head. At a site needing its sorting,
start §36 with e→D and one extra argument e. This
works also for local variables by the preceding
paragraph. For a nonnormal base, transport to Θ,
lift the resulting reduction and reflect the sorting
as at the end of §36. Lower to this sorted assignment.

At a lambda recover the domain at p, then obtain
the sorted body assignment. A body which is a
lambda supplies its introduction product. A body
assigned a literal sort supplies its axiom when
needed, since the ordinary introduction codomain
is sortable and converts to that sort. A variable
spine was treated above. The rule at p now accepts
the actual recovered sort. This gives the required
introduction, since its codomain converts to the
ordinary one. No sorting is requested on a join of
two arbitrary types. In particular no hypothesis on
an inferred sorting proof inside L was needed.

**Other tables.** Six in ★ also suffices for this
conclusion in each [Reforms](../research/claims/C015.md)
table, with the two input conditions and the base
condition checked after erasure to ★. No domain
restriction is needed there. Keep the original
ordinary judgment in an R-valid target. Apply the
one-sort result and C015's exact restoration to
obtain U with precisely the erased assignment found
and U ≡ Tσ. When that assignment was sorted and Tσ
ordinarily sortable, U has an ordinary sort by
correctness of types or the axiom argument above.
Restore the erased sorting a second time. At an
original literal target the erased literal assignment
forces exactly that target. Reforms includes all
functional tables and all tables admitting every
input pair. [C016](../research/claims/C016.md)
explains why the erasure argument cannot just be
used on every partial table. Its unsimplified return
has an R sort which the abstraction rule cannot use.

### One choice for every later use

In the mixed setting take §36 data H W₀ T₀ and
T ↠ T₀ in normal Γ, where H = Lσ:p has the
presentation just proved sufficient. Then we may
choose **U = T₀**, before any argument list is
specified. Indeed H has R sort p and C075 preserves
that very sort at U. Crucially U itself has §36
data, using the same H, the same walk and U ↠ U.
Apply §36 part 1 starting at U for every finite
list meeting its hypotheses. This is stronger than
choosing one U for finitely many first arguments.

If T is a product then so is U. For a hidden T one
can get a common sorted **product** if the hypothesis
holds at the first product of H instead. Use the
product projection in §36 to that product before
applying this argument. In §36 part 3 the single
introduction can now serve all the later applications,
by lowering its assignment to U. We do not claim
that every R-sorted reduct of H admits the same uses.

The input conditions themselves admit composition.
Suppose a has both conditions and b has the first.
Given a legal ordinary application a b, this term has
both conditions. The subject path uses the application
rule of G and congruence. Starting at the actual R
assignment of a, keep the exact principal return for
b, using its compatible R typing. That assignment
has data by §36, starting again at the arrow with
extra input e. To see the second condition, in the
normal base put e→ around a data witness, using a
normal template e→L for a terminal sort. Lift the
two paths by congruence. This composition assertion
uses a **normal base**, so there is no need to
extract a G witness from an inverted neutral map.

### At the fixed identity

Take the normal projection list of §1. In ★ assume
Six. In Ω⁺ assume Six there and the lambda domain
condition above in the normal expressions Xⱼ and E.
As in §1 assume the specialized declaration for the
next variable converts to Cⱼ→Xⱼ(q₍<ⱼ₎). Then

    ⊢R Xⱼ(q₍<ⱼ₎) : e
    ⊢R qⱼ : Cⱼ → Xⱼ(q₍<ⱼ₎)
    ⊢R E(q) : e .                                              (19)

Induct on the list. The preceding inputs have both
conditions, so the first assertion follows by the
template test. The formal z:Cⱼ accepts the earlier
actuals by successive domain joins and retains this
very return. Introduce λz:Cⱼ.z q₍<ⱼ₎ using the
first assertion. This is the second assertion.
The new input is normal. Its displayed assignment
is itself a normal template on the previous G values,
since Cⱼ is closed normal. It thus has both input
conditions, continuing the induction. Finally use
the test on E. No original R sort on a reduced
alternative to Xⱼ(q₍<ⱼ₎) has been assumed.

There is also a consequence before the last step
of B q ↠ E(q) in §1. After any prefix of head
contractions on B keep the remaining generic
lambdas. The test applies to λZ₍>ⱼ₎.E after the
first j inputs if those binders too meet the domain
condition. Its assignment converts to the residual
telescope ending in e. Apply to the remaining
actuals by joins. The result at e is literal.
This proves the R sorting along this particular
path. It leaves arbitrary internal reductions open.

**Check.** [literal.py](../experiments/overnight-identity-r2/literal.py)
uses k:(e→e)→(e→e), supplied by the identity at e→e.
Let X(k) = k (λv:e.v) e and Y(k) = k (λv:e.e) e.
The second projection at C = Πk:((e→e)→(e→e)).e→X(k)
takes assignment C→e→X(q₁) and the request is
C→e→Y(q₁). Enumeration verifies that neither
assignment reduces to the other. The normal expression

    Πu:C.Πf:((e→Y(k))→e). f (λd:e.j u d)

uses j, the second supplied variable, at the head
of a lambda body. The script checks its generic
and specialized R sortings, the six head steps from
the fixed identity call and the third projection
at the exact result. Two redexes are still present
there. These finite proofs use no assumption Six.

**Limit.** No argument here says an arbitrary
normal value has an R assignment with the second
condition. Six alone directly provides some sorted
assignment, with no such constraint on its syntax.
And (19) does not transfer the sort from E(q) to a
chosen reduct after the casts inside E are removed.
Thus it does not decide the loss in §34 or §35.

## 38. Comparing the first returns of hidden products

Return to §7 without Six. Suppose the assignment
of h changes from X to Y. They can both hide their
first product. If the new product still supplies
the **old first return**, we can handle arbitrary
terms, including all the inferred sorting proofs.
Only conversion of the two input types is needed.
Allowing the old return to take just one step
before the comparison would decide historical EP.

### Statement

Use any PTS and an R-valid target Δ. Use weak-head
reduction ⇝* as in [C068](../research/claims/C068.md#which-product-is-relevant).
Let Y have an R sort in Δ. Require that under every
R-valid extension, whenever a term convertible to the
weakened Y has ordinary sort q, that Y has R sort q.
Two sufficient conditions are [firmness](../research/claims/C093.md#1-which-replacements-are-permitted)
(in particular normality) and having R sort e with e
isolated for [Joint](../research/claims/C026.md#computing-the-test)
as in Ω⁺. The latter follows by comparing ordinary
sortings at a join. Weakening preserves these conditions.

Suppose in Δ, with open terms allowed,

    X ⇝* Πz:A.B       Y ↠ Πz:L.B       A ≡ L .                 (20)

There is no independence requirement on B. X need
not have an R sort. Given Γ ⊢R m:T and a substitution
σ into Δ, each variable image may have an R assignment
Y as above with X its specialized lookup type. Different
pairs are allowed, also mixed with exact assignments.
Then

    Δ ⊢R mσ:U       Tσ ↠ U .

The conclusion applies to a change of declaration,
by using the variable itself. Later variables can keep
their exact types, including occurrences of h. Neither
the subject nor any supplied argument has to reduce.
A literal sort is recovered exactly. For the historical
ending at Tσ, a final expansion when needed still
requires its own R sorting of Tσ.

**Application to the shape in §6.** Write e for
the chosen sort (called o there). Let W = (λh:X.Πu:e.t) a
have R sort e with u unused, and t have its R sort
in the context with h as there. Apply (20) to any
available R assignment Y of a. In Ω⁺ or ★, when t
has sort e this sorts t[a/h] at e itself. In particular
there is no first failed introduction of §7 even if h
is the function, its return uses the supplied argument
several times and later calls retain that argument in
their own declarations. The original sort of t matters
in a non-functional system.

### Recursive version and proof

Here is a stronger rule. Use [C093](../research/claims/C093.md)'s
passes with a fixed family of its endpoints in Δ, weakened
under binders. A pass acts structurally, or replaces a
whole term by a literal sort it reaches or by a convertible
endpoint. Write P₀ for this relation. For Pₙ₊₁ allow the
same structural and replacement rules, using Pₙ₊₁ for the
structural children. Also allow a whole change X to Y if

    X ⇝* Πz:A.B       Y ↠ Πz:L.C       A ≡ L       B Pₙ C .   (21)

Y must meet the sorting condition above and be **fixed**
in Δ. Under extra binders use only its weakening, even
in the recursive call on B,C. In particular C can use z
but cannot use the extra variables preceding z that are
absent from Δ. This follows by pulling a reduction from
weakened Y back through weakening. The old X can use
such variables. The index counts nested uses in the
comparison of returns only. Every pass preserves
conversion and Pₙ is included in Pₙ₊₁, by induction.
Equality is a pass already at zero.

For each n we have the following three facts.

1. **Plugging.** Substituting related terms for extra
   variables in a pass gives another pass at the same
   index. Use structural induction and weaken under
   binders. A literal target survives by substitution
   of the old inputs. A fixed endpoint survives by
   conversion. For (21) apply the **old** substitution
   to both B and C, leaving z bound. This preserves the
   old head steps by [mapHead](../formal/FrontierResearch/HeadFrame.lean#L42-L45).
   It leaves C and L unchanged apart from weakening.
   Thus the lower index suffices by reflexivity on the
   inserted terms, regardless of the index of the
   changes to those terms. This proves plugging by
   induction on the index and then the pass.
2. **Projection.** If M Pₙ N and M ↠ M′, then
   N ↠ N′ with M′ Pₙ N′ for some N′. Induct on n.
   For (21), given X ↠ X′, confluence and weak-head
   standardization give X′ ⇝* Πz:A′.B′.
   [Head.factor](../formal/FrontierResearch/TwinStream.lean#L42-L49)
   gives A ↠ A′ and B ↠ B′. Project B Pₙ C at the
   lower index to obtain B′ Pₙ C′ and C ↠ C′.
   The **same Y** works at X′ by reducing its
   exposed return to C′. This argument needs full
   reduction at the lower index. At the current index
   first cross one parallel step by induction on the
   pass, then iterate. Structural steps use the
   induction hypotheses on the children. In a root
   contraction cross the lambda and argument, then
   plug their changed versions. No whole replacement
   can change a literal lambda, since the old endpoints
   cannot expose a lambda and (21) requires a product.
   Literal and old endpoint changes survive by
   confluence. This is the [C093 projection proof](../formal/FrontierResearch/DependentDomainProject.lean)
   with the extra whole case.
3. **Application.** From (Πz:A.B) Pₙ U and a Pₙ b
   obtain U ↠ Πz:L.C with A ≡ L and B[a/z] Pₙ C[b/z].
   In (21) the old head path is empty. Use plugging
   on the return, raising its index before plugging.
   Structural products also use plugging. A whole
   C093 endpoint must expose an independent arrow
   whose return is an endpoint. Use that endpoint
   directly by conversion after instantiation. A
   literal target is impossible.

Here are the typing details. First prove that a pass
on a subject preserves its R sort. More generally,
start with an ordinary variable renaming into an
R-valid extension of Δ. Require R typings of the
renamed variables at passes from the renamed
lookups. A pass from the renamed subject of an
R derivation can be typed at a pass from the renamed
assignment. Induct on that derivation as in
[advance](../formal/FrontierResearch/DependentDomainAdvance.lean).

* At a whole change (21), the renamed subject X
  has its old assignment T in D. Join it with Y.
  Comparing both ordinary typings at the join after
  collapsing sort names gives T ↠ q for some literal
  sort q by [reduceSort](../formal/FrontierResearch/DependentDomainRead.lean).
  Ordinary regularity therefore gives X:q. The sorting
  condition gives Y:q in R. Use the literal pass
  on T. The old whole cases use C093's readback
  unchanged.
* Variables use their given assignments. Restrict the
  renaming at weakening. Keep the axiom at a sort.
  Use projection at assignment reduction. In the
  application case apply fact 3 and join the new domain
  with the actual assignment, lowering both. The return
  still uses the actual expression. Whenever the source
  assignment is a sort q, lower its changed assignment
  to q by conversion and normality.
* Form products using this exact recovery of sorts,
  extending the renaming by the new bound variable
  at its changed domain. At introduction first change
  just the domain in the product premise. This permits
  extending the renaming for the body proof. Then use
  the **same smaller induction** on the product, now
  with the resulting pass on the codomain as well.
  Introduce the lambda. The renamings are ordinary
  context maps throughout by conversion at the new
  variable.

Taking the identity renaming proves sort preservation
and hence its iteration over walks (finite sequences of
passes). Projection likewise iterates. For application
along a walk from a product, keep the same argument.
After each step project the next pass across the
exposure of the preceding product and use fact 3,
concatenating the return passes.

Now substitute for the variables of Γ, allowing any
R assignment reached by a walk from each specialized
lookup. Induct on the R proof, extending σ with the
exact variable under each binder. Use the given
assignments at variables, the preceding application
and projection properties, and exact sorts at product
formation. At a lambda invert the exactly sorted
specialized product. Transport the codomain sorting
along the body's assignment walk by sort preservation,
then reuse the original formation rule. This gives
mσ at an assignment reached by a walk from Tσ.
Join that assignment with Tσ and lower once. This
proves the claim, since (20) is a single pass.

### Separation and the one-step boundary

Take J,J′,D,D₀,a from §35. In Ω⁺ or ★ set

    Q(T) = (λr:D.T) a        r absent from T
    B(z) = Πf:J→e.f z
    X = Q(Πz:J′.B(z))        Y = Πz:J.B(z) .

All these declarations have R sort e. At f z lower
J′ to J if necessary. At Q lower the assigned input
D to D₀. Equation (20) holds and Y is normal. **No
C093 walk** goes from X to any reduct of Y. To get
from an application to a product some whole change
to an endpoint exposing a product is required.
Such an endpoint exposes an independent arrow.
This is impossible by confluence since normal Y
depends on its first variable. The same argument
works for

    X₁ = Q(Πz:J′. X → B(z))     Y₁ = Πz:J. Y → B(z) .

Here (21) uses the first change inside the new
comparison. For h:X₁ or h:Y₁, v:Y and k:J→e,
λz:J.λd:e.h z v k keeps exactly Πz:J.e→k z.
Stopping at h z instead gives different introduction
products. [expose.py](../experiments/overnight-identity-r2/expose.py)
checks both and the first returns at all 6 and 36
distinct reducts of X and X₁, counting the inputs.

What if (20) compares a return **one step below**
the first old product, even keeping its domain?
Take the single closed pair

    L = (λq:e.J) e
    X₂ = (λq:e.L → J′) e          Y₂ = D₀ .

Both types have R sort e. The first old exposure is
L → J′. Reducing its return once gives L → J, matching
Y₂ with convertible domains. The following implication
for this pair alone is equivalent to historical EP in
the respective test setting.

    For every b,  h:X₂ ⊢R b:e  implies  h:Y₂ ⊢R b:e .

Indeed EP gives this by ordinary context conversion
and the literal sort. Conversely X₂ ↠ D, so any proof
at h:D works at h:X₂ by exact substitution of that
variable with lowered assignment. [C106](../research/claims/C106.md#how-a-failed-change-reaches-these-exact-types)
supplies b:e at h:D lost under h:D₀ if EP fails.
Even asking only for some R-sorted reduct on the right
would then fail. In Ω⁺ use failure of universal EP,
and in ★ use failure for ★. The example checks the
position of the comparison. It gives no failing b.

**Verification scope.** A Lean stdin check with the
existing `HeadFrame` import proved the projection
implication in item 2 for (21), assuming projection
of an arbitrary relation on its returns. Its axiom
report was `propext`, `Quot.sound`. The finite-index
induction, typing theorem and equivalence here are
ordinary arguments. The outstanding direction is
when the **new** head return has already reduced
past the old one.

## 39. One argument is safe at the fixed change

Take [C106](../research/claims/C106.md)'s two types

    J′ = ΠX:e.Πf:X→e.Πx:X.f ((λv:X.v) x)
    J  = ΠX:e.Πf:X→e.Πx:X.f x .

Change h:J′ to h:J. The return in §38 goes the
wrong way for the direct test (20). Here is an
unconditional result for the whole proof. The next
section shows why the number one matters.

### Counting applications to h

Take any R proof, with the variable h marked. Use
§8's path from the body of each lambda introduction.
Go down lambda bodies and the functions of applications.
Only paths ending at h have a test. Read each such path
backwards from h with two counters initially zero.

* At a lambda add one to the first counter.
* At an application subtract one from the first counter
  if it is positive. Otherwise add one to the second.

The first counter counts introductions still on the
path. The second counts arguments supplied to h itself.
Thus (λv:A.h v) a counts as **one** at the outside.
The test requires the second counter to be at most
one at every tested body, including introductions
in inferred sorting premises. Arguments to h away
from those paths need no bound.

**Theorem.** In any PTS, substitute into an R-valid
context. Give h an R image of type J and every other
free variable its exact specialized assignment. If the
test passes for Γ ⊢R m:T, the instance has an R
assignment below Tσ. In particular at a literal sort
the answer is exact. The theorem also covers the
change of declaration in any R-valid target. It needs
neither Six nor a bound on the number of uses of h.

**Proof.** Carry §8's exact answer on a path ending
elsewhere. Carry a weak answer once the second count
is greater than one. This last answer cannot be the
body answer at introduction. On every remaining path
to h, the specialized old assignment consists of a
prefix of products of length the first count and the
following tail.

* At zero supplied arguments the tail is J′ or J.
* At one it is

        Πf:(A₁→e).Πx:A₂.f ((λv:A₃.v) x)      or
        Πf:(A₁→e).Πx:A₂.f x ,

  with all displayed Aᵢ convertible, in the context
  before f.

The new answer uses the identical prefix and tail
with the displayed identity application removed, if
present. This is always a reduction. This invariant
refers to **assignments**, even when these types have
no known R sorts.

Induct on the R proof. At h the given answer suffices.
Restriction at weakening and lifting under binders
preserve these data. Axioms and product formation
keep their sorts by the usual induction, since a weak
answer at a sort is exact. At assignment reduction
each prefix product survives. In the tail only its
type inputs and the identity can reduce. Reduce the
same fields on the new side and omit any work inside
a deleted annotation. The unmarked and weak cases
use §8.

At application join the domains and keep the return.
If the first count is positive, the same written
argument specializes both tails, preserving the
description. Otherwise supplying the first argument
starts all three fields Aᵢ at that identical argument
(or just two fields if the cast has already gone).
A second argument needs only a weak answer, by
confluence and instantiation of the lowered return.

At introduction the original product has been sorted
exactly by induction. If the body answer has the
displayed change, peel the prefix in this sorting.
In both tails, the final application of f must have
sort e by generation at f. Under the very same
declarations, f x also has sort e by joining A₁
and A₂. At zero these two types are both X.
Reform all products with the original rules and
introduce. This adds just the new prefix product.
All other introductions have an exact body answer.
This completes the induction.

### Two arguments and one possible declaration

Now work with e:e, (e,e,e) and isolation of e for
Joint, as in Ω⁺ and ★. Suppose in an R-valid Δ we
have A:e and F:A→e in D. Write I(T) = λv:T.v.
Consider the two possible returns

    T⁺ = Πw:A. F (I(A) w)        T = Πw:A. F w .             (22)

Suppose T⁺ ↠ Πw:G.M with an R sort. Follow that
particular reduction on the body, marking the initial
I(A) w. Keep the marks on copies, remove a mark
when its root contracts, and allow reductions in
the annotations. Thus each survivor has the form
I(Hⱼ) w where A ↠ Hⱼ, with Hⱼ independent of w
and of any younger variables. Erasing these survivors
gives M⁻ with F w ↠ M⁻. Indeed steps outside the
markers copy, discard or move them by substitution,
steps in a marked annotation disappear, and a
contraction of the marker gives exactly its erasure.
This also proves the assertion about Hⱼ by induction.

All of G and the surviving Hⱼ have R sort e in Δ.
For G invert the product. For Hⱼ follow the syntax
to the identity annotation using R generation, then
[drop](../formal/FrontierResearch/Thin.lean#L116-L128)
the extra binders. Use ordinary subject reduction
from A:e and isolation of e to recover e throughout.
The body M also has R sort e in Δ,w:G. It has that
ordinary sort by reduction from the original application
and ordinary context conversion.

**Sufficient condition.** If a single H satisfies

    Δ ⊢R H:e      A ↠ H      H ↠ G      H ↠ Hⱼ for all j,       (23)

then Πw:H.M⁻ is an R-sorted reduct of T. In particular
(23) holds if A has its R sort already. It also holds
when the finite list G,H₁,… has a member reducing to
all others. There is no need for the converse reductions.

To prove this, change w:G to w:H. The old derivation
still works by exact substitution and reduction of the
variable assignment. Now delete the remaining casts.
Here is the needed version of §9's marked deletion.
Keep w and its older context fixed. Allow marks only at
I(K) w with H ↠ K, weakened under younger binders.
Every further reduction projects as above, since the
class allows further reductions of K. Under plugging
at a younger binder a mark can be copied but its K and
w are independent of that binder.

Replay an R proof on a marked subject, changing any
younger declarations by the indicated deletions in
an R-valid target. Obtain a typing of the erased
subject at a deletion of its assignment. At a marked
root, **every assignment reduces from K** by lambda,
variable and application inversion. So w:H takes
that very assignment. For an unmarked variable use
its changed lookup. For weakening restrict the map,
retaining the fixed prefix. At application join the two
deletions of the input type by confluence, retaining
the changed return.
Plug the changed argument into it. For reduction
use projection. At a sort recover that exact sort.
For a lambda apply the product induction once on the
domain change and again also deleting the marks on
the body's assignment, as in §38. Products keep both
sorts. Equivalently, for weakening one can carry a
renaming of the old variables into this target with
their lookups changed by deletion. The newly supplied
w:H then stays available even if a premise omits it.
This gives M⁻:e, proving (23).

The declaration G itself is included in (23) because
the original proof can also use w:G at unmarked
positions, including **inside assignments used for
introduction**. Counting only the surviving written
casts would miss that demand. Section 40 gives the
two different uses with exactly one surviving cast
and one bare variable. Existence of a failing example
is conditional on failure of historical EP.

## 40. The second argument and the two copies

Use Ω⁺ for universal historical EP and separately ★
for EP in ★. In each setting each test below is separately
**equivalent** to the respective EP.

* In context h:J′, if the term

      λu:U.λd:e. (λp:E. h A F) r                              (24)

  has an R typing, it has an R-typable reduct in
  h:J. Here E = J→J′ and r = λs:J.s are fixed,
  U is closed and R-sorted at e, and A,F use only
  u,p. The final d is unused. There is just one
  h and it gets two arguments. The stronger demand
  of a typing of (24) itself is equivalent too.
* In context u:U take A,F in the extension p:E,
  of R types e and A→e respectively. Use (22) in
  this extension. If T⁺[r/p] has an R-sorted reduct,
  then T[r/p] has an R-sorted reduct.

In the second test the declarations hiding the two
products are

    W⁺ = (λp:E.T⁺) r          W = (λp:E.T) r .

Both have R sort e. They differ by contracting a
single identity applied to w at **its exact type**
under the product. Their first products are precisely
the two instances in the test. The construction below
even permits F = λw:A.B₁(w)→B₂(w) with one occurrence
of w in each Bⱼ. Contracting the outer call of F in T⁺ duplicates
the identity. Erase just its copy in B₁. This leaves
one cast and one bare use. Equivalently take

    Πw:A. B₁(w) → B₂(I(A) w)      versus
    Πw:A. B₁(w) → B₂(w) .                                    (25)

Use the analogous test with both Bⱼ of R sort e
under w:A. It is again equivalent.

EP implies the tests by ordinary context conversion
or ordinary substitution, followed by EP. For (24),
h takes J′ in D and the whole old typing transports.
At the new ordinary judgment, either permitted ending
requires an R typing of the unchanged subject. For
the other tests, T[r/p] itself has ordinary sort e.
At that literal sort a final expansion can only start
at e. In particular these positive directions have
the exact historical meaning of §1.

### Start with the known conditional loss

Assume failure of the corresponding EP. Put L = J→J.
By [C106](../research/claims/C106.md#how-a-failed-change-reaches-these-exact-types)
there is one C(s) with

    s:E ⊢R C(s):e      C(s) lost at s:L      C(r) lost closed. (26)

Here and below lost means **no reduct has any R
sort**. We use both losses for this same C. The closed
r has R type L and E ↠ L. All explicit products
introduced below use only e:e and (e,e,e), apart
from proofs already supplied in (26). The argument
also uses isolation of e for the one-sort conclusion
of §39.

We will need that C(y e) is lost for y:e→L.
Otherwise insert s:L and put λd:e.s for y in a
sorting of the alleged reduct. This is exact R
substitution. The resulting sorted subject reduces
from C((λd:e.s) e). Deleting the calls displayed
here gives C(s) by a [C074](../research/claims/C074.md)
path since the domain e is fixed. Project over the
reduction to the sorted subject and preserve the
sort, contradicting (26). All these losses persist
with unrelated declarations present. One can insert
older variables by weakening and discard unused ones
by [Thin](../formal/FrontierResearch/Thin.lean) or
close the needed fresh variables under products first.

### A declaration with two distinct uses

Abbreviate S(Z)=Z→E, T(Z)=Z→L, writing S₀=S(e)
and T₀=T(e) in this construction only. For convertible
B,O define

    G(B,O) = Πq:e→e.Πf:T(q O)→e.Πy:T(q O).
                 f (I(S(q B)) y)
    N(O)   = Πq:e→e.Πf:T(q O)→e.Πy:T(q O). f y
    P(X,Y) = Πj:e→e→e. j X Y .

The arrow chains in domains associate to the right.
G(B,O) contracts to N(O) in one step. If B,O have
R sort e then G has R sort e by joining T(q O) with
S(q B) in the identity call and at f. For N only O
is needed. P has R sort e when X,Y do.

Two facts about G are critical.

1. **Before supplying q.** If B is lost, every
   R-sorted reduct of G(B,O) reduces from N(O).
   Otherwise the identity survives with an annotation
   (q B′)→E′. Invert the sorting down to q B′ and
   its argument B′, where B ↠ B′. This argument has
   R sort e since the bound q has the fixed normal
   type e→e. Drop the extra binders. This contradicts
   loss. If the identity has contracted, all remaining
   steps project to N(O). The only contractions across
   these displayed fields could be that identity,
   since f and q are bound variables.
2. **After supplying q.** To use G as an assigned
   type we can put κ=λt:e.e for q. Both κ B and κ O
   reduce to e. We may now retain a cast at **S₀**
   even if B has no R typing. Only the assignment
   reduces. If the cast in G had already gone, the
   same calculation at N gives the bare y instead.

Let π₁,π₂ be the two selectors λa:e.λb:e.a and
λa:e.λb:e.b. Define

    f₀ = λz:S₀. e→C(z e)          M(y) = C((I(S₀) y) e)
    Bⱼ(v) = Πy:T₀.Πk:((e→M(y))→e).
                 k (λd:e. v πⱼ κ f₀ y e) .

There is just one v. We have f₀:S₀→e by (26).
For y:T₀, reduce the input alone of S₀→S₀ so
I(S₀) y still has type S₀. Thus M(y):e by (26).

* If v has an R assignment reducing to P(X₁,X₂)
  with Xⱼ = G(B,O), then Bⱼ(v) has R sort e.
  Use πⱼ to select the component. After κ, reduce
  the assigned inputs and the surviving cast
  annotation as in fact 2. Join T₀ with S₀ at f₀.
  The call through y can keep f₀ (I(S₀) y) as its
  assignment. This exposes e→M(y), so the final
  application has assignment M(y). Form the lambda
  and apply k. This uses **no sorting** of Xⱼ.
* Suppose v is neutral with variable head and
  every product assigned by R to any reduct of v
  reduces from P(X₁,X₂), with Xⱼ = N(O). Use this
  bound also under weakening, as holds in the two
  uses below. Then Bⱼ(v) is lost. Indeed invert any
  sorted reduct to the lambda at d. All its body
  assignments reduce from C(y e). To check this,
  follow the applications from v. At πⱼ the bound
  becomes πⱼ X₁ X₂, whose head exposes the selected
  N. At κ the next product has return with no cast.
  Supplying f₀ and y bounds the result by f₀ y.
  Its first product is e→C(y e). Each bound follows
  from product factorization as in §38 and allows
  further reductions of the arguments in all copies.
  The neutral head prevents a root contraction of
  the subject applications. The introduction at d
  requires an R-sorted reduct of C(y e), impossible.
  Here T₀ is normal. Drop d and k and use (26) as
  above.

The two neutral inputs will be a variable and u r
for a variable u with product type. For the latter,
r is normal and inversion gives the bound by the
original instantiated codomain. Reducing that
product before applying u cannot escape the bound.

### Two possible declarations for the same variable

Use O(p) = (λs:E.C(s)) p, of R sort e for p:E
and also for p:L or p = r, by lowering only the input.
Use these abbreviations.

    D(p) = G(O(p),O(p))           Z(p) = N(O(p))
    K(p) = P(G(C(p),O(p)),D(p))   K⁻(p) = P(Z(p),D(p))
    V(p) = P(D(p),Z(p))           Q(p)  = P(D(p),D(p))
    U = Πp:L.V(p)                 v(p) = u p     for u:U .

All four pair types are convertible. All are R-sorted at e for p:E.
At p:L or p = r we have the same sort for K⁻,V,Q.
The closed U therefore has R sort e. In both cases
v(p) has assignment V(p). In particular

    B₁(v(r)) has R sort e       B₂(v(r)) is lost.

For **any** R-sorted reduct K′ of K(r), the first
component of K′ reduces from Z(r). Invert P using
the normal j and apply fact 1 to C(r), lost by
(26). Thus in x:K′ the expression B₁(x) is lost.
In contrast in x:K⁻(r), B₂(x) has R sort e.

For any of these assignments to x put

    Oⱼ(p,x) = (λt:Q(p).Bⱼ(t)) x
    Yⱼ(p,x) = G(Bⱼ(x),Oⱼ(p,x))
    Zⱼ(p,x) = N(Oⱼ(p,x))
    A(p) = (λx:K(p).P(Y₁(p,x),Y₂(p,x))) v(p)
    F(p) = λw:A(p). B₁(w)→B₂(w) .

The Oⱼ are R-sorted at e, since t:Q(p) passes
both tests and the application needs only a join.
They reduce to Bⱼ(x). Hence Zⱼ always works and
Yⱼ works whenever Bⱼ(x) has R sort e.

For p:E both components of K(p) retain their casts.
Thus A(p):e in R. Also F(p):A(p)→e in R. For this
last proof reduce the **assignment** of w at the
root of A(p). Both Yⱼ still retain their casts.
The first bullet on Bⱼ applies, even for a component
which would be impossible to sort after that step.

Write A₀ = A(r), v₀ = v(r). Here are two R-sorted
reducts of A₀, both of sort e.

    G₁ = P(Y₁(r,v₀),Z₂(r,v₀))
    G₂ = (λx:K⁻(r).P(Z₁(r,x),Y₂(r,x))) v₀ .

For G₁ contract the outer call and erase the second
cast. Use B₁(v₀):e. For G₂ keep the outer call,
erase the first cast in K and the first in its
body. Use B₂(x):e under K⁻, then join the input
with V(r). In w:G₁ we can type B₁(w) at e.
In w:G₂ we can type B₂(w) at e. Again use just
the assignment at the root of G₂.

**No single choice works for both.** If A₀ ↠ G
with G R-sorted, at least one Bⱼ(w) is lost in
w:G. Include all older variables as above.

* If the root contracted, G reduces from
  P(Y₁(r,v₀),Y₂(r,v₀)). All earlier steps can be
  made after substitution. The second component
  is R-sorted by inversion at j. It reduces from
  Z₂(r,v₀) by fact 1 and loss of B₂(v₀). Thus
  B₂(w) is lost.
* If the root survives, its annotation is a sorted
  reduct K′ of K(r), and its body is a sorted
  reduct of P(Y₁(r,x),Y₂(r,x)) in x:K′. Use R
  generation at the application, lambda and product.
  The first component must reduce from Z₁(r,x)
  by fact 1 and loss of B₁(x) there. After head
  contraction of G its first component still
  reduces from Z₁(r,v₀). The bound on assignments
  to w after the selector follows by factoring
  through this first product. Thus B₁(w) is lost.

### Closing the two tests

The first product of W⁺ reduces to

    Πw:G₁. B₁(w) → B₂(I(G₂) w) .

Indeed contract F(r) on its argument, erase just the
first copy of the identity and reduce the two copies
of A₀ independently. This product has R sort e.
For the second component, I(G₂) w has assignment
G₂ by the join of G₁,G₂ and its lambda is legal
since G₂:e. Thus both Bⱼ tests succeed. The same
reduct is available on the left of (25).

The first product of W has **no** R-sorted reduct.
Suppose one existed. Its domain gives a sorted G
below A₀. If F(r) has contracted on w, invert the
arrow in its body. Both Bⱼ(w) must then have sorted
reducts at this single G. If the call remains, invert
the application and its lambda. Its reduced annotation
is itself a sorted reduct of A₀. Under **that**
declaration the arrow again supplies both sorted
reducts, since the arrow has a literal sort by product
generation. Both cases contradict the preceding
paragraphs. This also proves loss on the right of
(25).

For (24) use A=A(p) and F=F(p). Under h:J′ the
two arguments give exactly T⁺. It has R sort e
before substituting r, by direct formation with
A(p),F(p). Introduce at p:E and apply to r using
E ↠ L. Lower the result to the displayed sorted
product with G₁,G₂ and introduce the two outer
lambdas. Thus (24) has an R typing. The introduction
product proofs need no uses of h. On its path, the
only two applications supplied to h are A and F
as counted in §39.

Under h:J, suppose **any reduct** of (24) has any
R type. Restore u:U if its annotation reduced, by
exact substitution of the variable at the reduced
type. Invert the introduction at d. Every assignment
to a reduct of its body reduces from T[r/p].
For a retained application, invert its lambda.
Its body is still h A′ F′ with A,F reduced under
p. The normal J bounds the assignment there by
Πw:A′.F′ w. Any reduction of that assignment before
applying to r is still a reduction after substitution.
For a contracted application, the arguments reduce
from A(r),F(r) and the same variable calculation
applies directly. Thus the lambda at d needs an
R-sorted reduct of the first product of W. Drop d
and the unused older h, which does not occur in
U or the product. This contradicts the loss just
proved.

This constructs the claimed failures **only from**
a failure of the respective historical EP. In
particular an actual counterexample still requires
the missing C in (26). The proof does not presume
that an absent R sorting of a chosen representative
rules out all final expansions. The new judgment
for (24) has the ordinary type from the old side
and neither ending can exist if all those R typings
are absent. The printed orientation remains separate.

**Checks.** A Lean stdin test with the existing
`DelayedTreeChain` import verified the implication
from a sorted reduct of C(y e) to one of C(s) at the
same sort. The inputs were e:e, (e,e,e) and an R
sorting of L at e, with an arbitrary older context.
Its axiom report was `propext`, `Quot.sound`.
[fork.py](../experiments/overnight-identity-r2/fork.py)
uses a positive C106-style C with **both** typings,
so (26) does not hold. It checks the two head paths,
the distinct reducts G₁,G₂, the old split introduction
and an R answer for the changed subject. The full
conditional construction and §39 are ordinary proofs,
without independent review or Lean certification.

## 41. Two disjoint changes can be undone together

Say that two R-sorted reducts G₁,G₂ of A **conflict**
for two tests U₁(v),U₂(v) if each Uⱼ has an R sort
under v:Gⱼ, yet for *every* R-sorted reduct G of A
some Uⱼ is lost under v:G. Use one fixed older context.
This includes arbitrary further reduction of the tests.
If A has an R sort there is no conflict. Under v:A
its variable has both assignments by reduction, so
exact substitution gives both tests. More generally
any R-sorted reduct of A above both choices suffices.

Here are two exclusions. In ★, for a conflict between
two individual β steps their positions must be **nested**.
If A exposes a product, neither step can be its
weak-head step. In §42 this still leaves one pair of
nested steps inside a product which tests the whole
question.

### Reconstructing a typing before two disjoint reductions

Use an arbitrary PTS. From a common term m change one
subterm by any reduction on one side and a disjoint subterm
by any reduction on the other side. Neither position
contains the other. Suppose the resulting terms have
R types in the same context. Find the first node where
the paths separate. Use these conditions just there.

* At an application there is no condition. Choose the
  side that changed the argument.
* At a product or lambda choose the side that changed
  the declaration. Require that the unreduced domain
  can take the R sort of the reduced domain in the chosen
  formation proof. This condition is automatic for a
  functional specification. The opposite proof provides
  an R sorting of the unreduced domain. By ordinary
  subject reduction and uniqueness the two sorts agree.

Then **m has the exact R type of the chosen side**.
In particular we need no ordinary typing of m in
this result. For the local condition use formation
proofs reached by inversion down the common prefix,
as specified below. For a lambda take the formation
proof of its introduction product.

At an application let f ↠ g and a ↠ b. Invert the
two proofs to get

    g : Πx:X.Y       a : X
    f : Πx:A.B       b : A       B[b/x] ↠ U .

Here U is the assignment of f b. In D the reduct g
also has type Πx:A.B. By
[commonDomain](../formal/FrontierResearch/SortPaths.lean#L88-L101)
A and X have a common reduct. Lower the input alone
of the assignment of f, and lower the assignment of a
to this same reduct. Apply, then lower B[a/x] through
B[b/x] to U. This is the part where using uniqueness
of *all* assignments would be too strong.

At a binder let A ↠ A′ be the change. Take A at
the required sort. Transport the unchanged body proof
under x:A′ back to x:A by exact substitution, giving x
the assignment A′ by reduction. Do the same for the
codomain sorting at a lambda. Form the product with the
same rule. For the lambda, introduce and lower Πx:A.B
through Πx:A′.B to the chosen assignment.

For completeness pass back along the common prefix.
At an application invert on each side and reconstruct
the changed child at the chosen premise type. Use the
other premise from that same side. When restoring the
argument, reduce the result through the instance at
the chosen argument before the final assignment reduction.
Under a common binder, if the body changed, use the chosen
domain proof and, for a lambda, its product proof unchanged.
If the declaration changed, recurse on its two sort
proofs and transport the chosen body and any codomain
proof exactly as at the binder split. These inversions
are R generation, including weakening and all trailing
assignment reductions. Thus no assignment above the
split needs a new choice.

This proves the disjoint exclusion by taking m=A
in the definition of conflict. A Lean stdin check
proved the application implication for all specifications
from `Red f g`, `Red a b`, `R Γ (g a) T` and
`R Γ (f b) U` to `R Γ (f a) U`. It used the existing
`Pair`, `Root` and `SortPaths` imports. The axiom report
was `propext`, `Quot.sound`. The full argument here is
an ordinary proof.

### Why the local sort condition appears

Use four distinct sorts a,b,c,d, only the axioms
a:b, a:c, b:d and only the rules

    (d,d,d)       (c,b,d)       (b,c,d) .

Put Y = (λz:b.a) a. Then Y has R sort b, and Y → a.
Changing either Y in Πx:Y.Y gives R sort d, using
a:c on the changed side. Changing both works too.
But the original product has **no ordinary typing**.
Indeed any literal sort of Y must be b. Invert the
application and lambda in D. The introduction codomain
for a is convertible to b or c, and must itself have
a sort. Conversion to c would imply a sorting of c by
confluence and ordinary subject reduction, impossible.
Thus instantiation can only give a type convertible to
b. This argument also works under the binder. There is
no rule on b,b. This refutes unconditional reconstruction
from disjoint changes in the absence of functionality.
It supplies no example with an ordinary typing at the top.

### The first product

Suppose A has a product reduct and one sorted choice
Y is on its weak-head path up to and including its first
product. In ★ there is no conflict. The same holds in
Ω⁺ when A has ordinary sort e. Indeed Y then has R
sort e by ordinary subject reduction and isolation of e.
For the other choice X the first product of A reduces
to the first product of X by
[head factorization](../formal/FrontierResearch/TwinStream.lean#L42-L49).
Thus Y supplies even the exact first product of X.
Apply (20) in §38 to give its test to v:Y, while the
test for Y already works. No R sorting of the exposed
product was used.

## 42. One nested pair of steps inside a closed product

Here is a smaller test for the unknown in §7. Work
in Ω⁺ for universal historical EP and separately in ★
for historical EP in ★. In either setting, failure
is **equivalent** to the following existence claim.

* A closed product A₀ has ordinary sort e. It has two
  one-step reducts G₁,G₂ of R sort e, with the redex
  of the second strictly inside the first. Each takes
  one step to the same G₃ of R sort e. All four terms
  are different. All four steps in this diagram take place
  in the codomain, with unchanged normalizable domain.
* In the sense of §41, G₁,G₂ conflict for tests of R
  sort e. Each test is closed except for **one**
  occurrence of v. Both use it first as v t, with
  t bound at the same closed normal type.

For the easy direction, if EP holds then A₀ itself
has R sort e, by either allowed ending. Hence there
is no conflict. For the other direction we give the
construction. It also removes the older u:U from all
the tests in §40, including (24) and the two hidden
products. No failing input is known.

### A test with a variable in function position

Use E,L,J,J′,r, I, P, G, N, πⱼ and the first test
B₁ of §40. To specify C precisely, start with the
[C095 data as used in C106](../research/claims/C106.md#how-a-failed-change-reaches-these-exact-types)
from failure. Choose names avoiding capture.

    ⊢R X:e      ⊢R Y:e      X ≡ Y
    z:X ⊢R C₀(z):q           C₀(z) lost at z:Y
    F₀ = λz:X. e→C₀(z)       M₀(z) = C₀(I(X) z)
    Test(M,b) = Πk:((e→M)→e). k (λd:e.b)
    C(a) = Πs:J.Πz:Y. Test(M₀(z), a s X F₀ z e) .

The names k,d are fresh. When M has an R sort
and b has R type M, Test has R sort e by the
mixed rules. Conversely **any** sorted reduct of
Test forces an R-sorted assignment for a reduct of b.
Invert the product, the call to the bound variable
and the lambda at e. Substitute e for d, then
strengthen past k as in [C106](../research/claims/C106.md#why-allowing-any-typed-reduct-does-not-help).
Assigned types of b cannot acquire a free k that
is absent from b and its dependencies, by the R
induction in [Thin](../formal/FrontierResearch/Thin.lean).

In a:E, C(a) has R sort e. Indeed I(X) z can take
type X by lowering only its assigned input. Thus
M₀(z):q and F₀:X→e in R. Under s:J the call a s
has type J′, so the body of Test can use exactly
M₀(z). On the other hand C(a) is lost if a s
cannot reduce to a lambda and every R assignment
of every reduct of a s reduces from J, uniformly
under the additional binders. Reopen any reduced
declaration of z at Y using the variable by reduction.
The successive applications force the final assignment
below C₀(z), just as in C106. Concretely, the
assignments after X,F₀,z reduce from the successive
instances of J, ending at F₀ z. All product reducts
of this last assignment reduce from e→C₀(z).
Supplying e and inverting Test would therefore give
an R-sorted reduct of C₀(z). Remove s and the older
unrelated variables, for example by forming the
product at z:Y using its mixed rule, strengthening
and inverting again. This contradicts loss.

This proves (26) for this C, since a:L and a=r
both force the indicated behavior of a s. It also
applies to a=y e with y:e→L. We use one more
instance. Put

    H₁₁ = P(E,E)       H₀₁ = P(L,E)       H₀₀ = P(L,L) .

For y:P(X₁,X₂) with each Xⱼ equal to E or L, the
expression C(y πⱼ) has R sort e if Xⱼ = E and is
lost if Xⱼ = L. In the latter case y πⱼ has no
head contraction. Any product assigned to it by R
reduces from L. Indeed its assignment is below
πⱼ X₁ X₂ by inversion, and this exposes the normal
L by weak-head reduction. Thus (y πⱼ) s forces
exactly J and the preceding proof applies. No
claim is needed that every *unexposed* assignment
is below L. Each E → L is a single β step, and
H₀₀ is normal.

### Making the two changes

For y at any of the H types, define

    c(y) = y π₁       V(y) = C(y π₂)       f = λz:E. e→C(z)
    M(y) = C(I(E) c(y))
    D(p,y) = Πs:J. Test(M(y), p s E f c(y) e)
    O(p,y) = (λb:E.D(b,y)) p .

Here D(p,y) names a term. We write ⊢D for ordinary
typing as before. The assignment of c(y) reduces to
E or L. Thus I(E) c(y) can take E and M(y) has R
sort e. If p:E then D(p,y) has R sort e. Use
p s:J′ to get M(y) as the final assignment.
Also O(p,y) has R sort e both for p:E and for
p=r, since the input E can lower to L.

For p=r and y:H₁₁, D(r,y) still has R sort e.
Use r s:J to get C(c(y)) as assignment, itself of
R sort e. Lower M(y) to this term in the input of
k. But for y:H₀₁ or y:H₀₀, D(r,y) is lost.
As before, r s tracks J, so every final assignment
on every reduct reduces from C(c(y)). Test would
force an R-sorted reduct of that term, impossible by
the first selector. Independently V(y) has R sort e
at H₁₁ and H₀₁, and is lost at H₀₀ by the second
selector.

Use the two operations G and N in §40. Recall
that G(B,O) contains I((q B)→E) applied to a
bound variable of type (q O)→L. Contracting this
identity erases the occurrence of B and gives N(O).
Here O ↠ B. Set

    B⁺(p,y) = P(G(D(p,y),O(p,y)), V(y))
    B⁻(p,y) = P(N(O(p,y)), V(y))
    Z±(p,w) = (λy:H₀₁.B±(p,y)) w .

The desired product and its reducts are

    A(p) = Πw:H₁₁. Z⁺(p,w)        A₀ = A(r)
    G₁   = Πw:H₁₁. B⁺(r,w)
    G₂   = Πw:H₁₁. Z⁻(r,w)
    G₃   = Πw:H₁₁. B⁻(r,w) .

From A₀, contracting the outer call on w gives G₁.
Contracting the identity in its body gives G₂.
Do the remaining step in either order to obtain G₃.
The two forms of the body and the presence of the
outer call distinguish all four corners. The outer
argument w can take exactly H₀₁ by lowering from
H₁₁. At the inner identity a **join** is used.
The written declaration there differs from its input.

For p:E we have A(p):e in R by formation, using
D(p,y) and V(y) at H₀₁. Thus ⊢D A₀:e by ordinary
substitution, using r:L and E ≡ L with E:e.
G₁ has R sort e using the two good tests at H₁₁.
G₂ has R sort e since D is no longer required at
H₀₁, and G₃ similarly at H₁₁. In particular the
common reduct itself has the desired sort.

### Why even the common reduct does not work

Take

    Left(v)    = Πt:H₀₀. B₁(v t)
    Right(p,v) = Πt:H₀₀. Test(Z⁻(p,t), v t) .

The B₁ here is the first probe from §40, with the C
just defined. For p:E and v:A(p), both terms have R
sort e. Lower H₁₁ to H₀₀ in the assignment of v.
Then v t can take Z⁺(p,t). For Left lower this assigned
type through its outer call, leaving G intact, and
use the first bullet on B₁. For Right, Z⁺(p,t) itself
has R sort e. In forming this type the bound y has
type H₀₁, and the input H₀₁ of the lambda can lower
to H₀₀ for t. The same proof sorts Z⁻(p,t), which
is available as the assignment of v t by reduction.

Now specialize to r. Under v:G₁ the Left test
has R sort e since v t can use B⁺(r,t) with G
intact. This time B⁺(r,t) need not have an R sort.
Under v:G₂ the Right test has R sort e since v t
can take Z⁻(r,t), which has R sort e as before.

Consider **any** R-sorted reduct of A₀. It is
Πw:H′.W with H₁₁ ↠ H′. Under v at this product
the neutral term v t in the tests cannot reduce.
All its assignments are below W[t/w] by inversion.

1. If the outer call in the codomain contracted, W
   reduces from B⁺(r,w). Any earlier internal
   reductions project past the contraction. Therefore
   W[t/w] reduces from B⁺(r,t). An R-sorted reduct
   of this pair would give an R-sorted reduct of V(t)
   by inversion at the selector variable of normal
   type e→e→e. This is impossible at H₀₀. Hence
   Right(r,v) is lost, by the necessary condition
   for Test. In removing the older v from the
   contradiction, t has a closed type, so one can
   also close at t and invert as before.
2. If that call remains, its function is a lambda
   at a reduct of H₀₁. Invert the sorting of W down
   to its body. The body's type is a literal sort by
   product generation. Invert the pair. This gives
   an R-sorted reduct of G(D(r,y),O(r,y)) under y
   at H₀₁ or H₀₀. In both cases D(r,y) is lost.
   Thus the identity in G must have gone, by fact 1
   in §40. The body therefore reduces from B⁻(r,y).
   The actual argument w has no step. After applying
   v to t, every **product** assignment reduces from
   B⁻(r,t) by factoring through the head contraction
   of the retained call. The second bullet on B₁
   gives loss of Left(v). Indeed its selected first
   component now reduces from N(O(r,t)).

These arguments apply under the unused binders of
the probes as well. This proves conflict with no
restriction on the number of later reductions.
In G₃ both reasons for loss apply directly.

### Back to the lambda in §7

Set

    F(p) = λv:A(p). Left(v) → Right(p,v)
    m = λd:e. (λp:E. h A(p) F(p)) r .

The only free variable of m is h. Under p:E,
F(p) has R type A(p)→e. At h:J′ the two arguments
to h give Πv:A(p).F(p) (I(A(p)) v), of R sort e.
Introduce the lambda at p and supply r by lowering
the assigned input. In this assignment contract F(r)
on the identity call. Erase the first copy of the
identity, and take **one step each** in the two
remaining copies of A₀, choosing G₁ and G₂.
The result is

    Πv:G₁. Left(v) → Right(r,I(G₂) v) .

It has R sort e by the split witnesses above and
G₁ ↠ G₃ ↞ G₂. In particular I(G₂) v takes G₂,
by lowering the assigned input without lowering
the output. This gives the missing sorting premise
for the lambda at d and an R typing of m.

At h:J, every reduct of the body of this last lambda
can only receive assignments below Πv:A₀.F(r) v.
This is the inversion at the end of §40, with no
outer u. The product has no R-sorted reduct. Whether
F(r) has contracted on v or remains a lambda applied
to it, a sorting would give the two test sortings
under the same R-sorted reduct of A₀. This contradicts
conflict. Therefore m has no R-typable reduct in the
new context. Its old typing transports in D by
ordinary conversion, and each allowed ending at the
transported judgment requires at least one R typing
of m itself. Conversely EP gives this typing at once.
This proves the claimed version of (24).

For the hidden products, wrap each of those two
returns under λp:E and apply to r as in §40.
They have R sort e and differ at the single exact
identity under Π. The earlier one exposes a product
with the displayed split sorting available below it.
The other exposes a lost product. The same argument
works with the inlined pair (25). This argument assumes a
**hypothetical failure**. The initial lost C₀
remains to be found or ruled out. The printed rule has a
different orientation.

**Control.** [nested.py](../experiments/overnight-identity-r2/nested.py)
uses a positive instance of the same shape with an
available final assignment on both sides. It checks
the four distinct terms, all four single β steps,
the two hidden exposures, the chosen introduction
and a successful new typing. This tests the syntax
and positive rules only. The conflict implication
is a draft ordinary proof, without Lean certification
or independent review.

## 43. The two uses need never appear in the subject

In (23) the surrounding declaration G really matters
even when **all** written occurrences lie inside one
surviving identity. In fact the variable can occur
exactly once in **every** reduct of the earlier product
and exactly once in every reduct of the later one.
This restricted test still decides historical EP.
Duplication takes place in an assignment that is
needed in a sorting proof.

### Testing an exposed codomain with one argument occurrence

Here is a pointwise fact. Work in an R-valid
context with e:e and (e,s,e) for all s. Suppose
D has R sort e, z has an R type convertible to D,
and f has R type X→e with X convertible to D.
Suppose f z ⇝* e→U, stopping at its first product.

Use the two operators from [C107](../research/claims/C107.md),
writing ρ,ρ′ to distinguish them from r of §42.
Use a third operator κ and fresh names throughout.

    B = ΠT:e. (T→e) → T → e
    ρ  = λT:e.λa:T→e.λx:T. a x
    ρ′ = λT:e.λa:T→e.λx:T. a (I(T) x)
    κ  = λT:e.λa:T→e.λx:T. (a x)→e
    Q(D,f,z) = Πj:B. j D f z
    Read(D,f,z) = Πu:Q(D,f,z). (u κ) (λd:e. u ρ e) .          (27)

All three operators have R type B. Both ρ and κ
are normal. In Q each of the three data occurs
only once as an argument. **No raw step** can turn
j D f z into f z since j stays a variable.

The following are equivalent.

1. U has an R-sorted reduct.
2. Read has R sort e.
3. Read has a reduct of some R sort.

For 1 to 2, sort Q by joining inputs separately at
f and z in the application of j. The applications
u ρ,u κ can take ρ D f z,κ D f z as assignments.
The first exposes e→U. Apply to e, give u ρ e the
chosen sorted reduct of U and introduce at d.
The other assignment reduces through (f z)→e to
(e→U)→e. Lower it to match the introduction
and form the product.

For 3 to 1, invert the product and application. The
head u stays a variable and the lambda retains its
form. Restore u:Q(D,f,z) by exact substitution of that
variable if the declaration has reduced. Every
assignment of a reduct of u ρ reduces from ρ D f z.
Hence every assignment of a reduct of u ρ e reduces
from U by head factorization. The lambda requires
one such assignment to have a sort. Remove d and u
by strengthening, since U is independent of both.
This gives 1. The implication from 2 to 3 is immediate.

A Lean stdin check proved the bound just used, even
with two dependent calls. If the assigned lookup of
u is below Πx:A.C, and C[a/x] has first product
Πy:X.Y, then every R assignment of every reduct of
u a b reduces from Y[b/y]. It used the existing
`Pair`, `Root` and `TwinStream` imports. Its axiom
report was `propext`, `Quot.sound`.

One can use ρ′ in place of ρ, given a first
product e→U′ of f (I(D) z). The exact same
equivalence holds for U′. Indeed ρ′ D f z exposes
that product. At u κ the input f z need only join
the chosen arrow since f (I(D) z) ↠ f z. No change
to κ is necessary. Thus supplying the delayed
operator in the **subject** can have the effect of
inserting the cast in z in the **assignment**.

### Use the fact inside the closed product of §42

Start again from a hypothetical EP failure in the
respective setting. Keep the letters of §42, including
the three choices G₁,G₂,G₃. Define

    U(p,x) = Left(x) → Right(p,x)
    D(p) = Πw:H₁₁. Z⁻(p,w)
    f(p) = (λb:E. λx:A(b). e→U(b,x)) p
    W(p,z) = Read(D(p),f(p),z)
    F(p) = λv:A(p). W(p,v) .

In p:E and also at p=r, the function f(p)
has R type A(p)→e. Introduce at b before supplying
p. At r, lower just the assigned input using E ↠ L.
No R sorting of A₀ is required. Also D(p) has R sort
e in both cases, D(r)=G₂ and A(p) → D(p). The needed
head path for f(p) z takes two steps. Thus

    W(p,z) has an R-sorted reduct
      iff W(p,z) has R sort e
      iff U(p,z) has an R-sorted reduct                         (28)

whenever z has an R type convertible to A(p).

For p:E and v:A(p), U(p,v) has R sort e by §42.
Thus F(p) has R type A(p)→e. In contrast, at r take
**any** R-sorted reduct H of A₀. In v:H the term
U(r,v) is lost by the conflict of §42. This includes
reduction under the unused binder of its arrow,
which can be removed by strengthening. It follows
that W(r,v) is lost at *every* such H.

But in v:G₁ put z=I(G₂) v. The assigned input
of I(G₂) can lower to G₃ to accept v. Then
U(r,z) has the R-sorted one-step reduct

    Left(v) → Right(r,I(G₂) v) .                              (29)

The step contracts the unique cast in Left. Hence
W(r,I(G₂) v) itself has R sort e by (28). In this
proof the use of v at G₁ in (29) is **solely in
the assignment** of u ρ e. The written W contains
no bare use of v.

### Exact consequences for the hidden return

Use this F in (22) at p=r. The early product reduces to

    Πv:G₁. W(r,I(G₂) v) .

Indeed open F, take the outer step in A₀ on the
declaration and the inner step on the annotation.
This product has R sort e. Its cast annotation by
itself would pass (23) with H=G₂ if one omitted G.
But the other product Πv:A₀.F(r) v is lost. Inverting
a sorting after F contracts forces W(r,v) at some
sorted H as above. If F remains, invert its lambda
instead. Its body is a product, hence has a literal
sort. Either case contradicts (28). The same argument
proves loss after just the step deleting the cast in
the displayed sorted product, keeping G₁ fixed.

For the occurrence count, the function F uses its
parameter only at j v under the two products in (27).
The variable j stays bound. Internal reductions can
neither move nor copy this occurrence. Before F
contracts the outer v occurs only in its argument,
with or without the cast. Afterwards the occurrence
is at j v or j (I(K) v) with K a reduct of A₀.
All other fields are independent of v. These forms
are closed under every step. In particular **no
reduct of the written term exhibits (29) at this v**.

Wrap the two products under λp:E before plugging r,
as in §42. They again give closed declarations of
R sort e differing by an identity at the exact
domain. Their first products are the ones just
analyzed. Using this F in m of §42 gives the same
old typing and the same loss at h:J. The ordinary
typing and both final-step checks are unchanged.
Conversely EP gives an R sorting of the later
product at its ordinary literal sort. Thus the
restricted question with one use throughout is
equivalent to EP. It is still open.

We can also move the delayed step inside ρ′. In the
product Πv:G₁.W(r,v), replace the occurrence of ρ
inside Read by ρ′. Its new assignment exposes
e→U(r,I(G₂) v) since D(r)=G₂. The result has R sort
e by (29) and the variant of (27). Contracting the
**only** redex of ρ′ loses every sort on every reduct.
That redex uses x at its exact type T. This time v
itself is always bare and occurs exactly once in
every reduct, even before the step.

### A one-variable version

In fact the ρ′ test alone can use a fixed closed
D and z. In (27) take D=E, z=r, f=λs:E.e→C(s)
from (26). Thus the whole context can be just
u:Q(E,f,r). In it the two fixed subjects are

    λd:e. u ρ′ e             λd:e. u ρ e .

The first has an R type using C(I(E) r), sorted
by exact substitution at E. For the second, every
assignment of the call reduces from C(r), lost by
(26). Thus its lambda has no R type. The first
subject has exactly one redex and the second is
normal. Ordinary subject reduction gives the second
the same ordinary type. Neither permitted ending
can avoid an R typing of the second subject. In
the reverse direction EP gives such a typing for
every pair with the first subject R-typed.

This simpler form uses C106 and C107 directly.
The point of §42 in the stronger construction is
loss at *every* alternative declaration for v,
even the very annotation G₂ used for the cast.

[concealed.py](../experiments/overnight-identity-r2/concealed.py)
checks a positive input, counting one written use
and two in the forced first return. It requires the
old introduction to take both prescribed reductions,
including the single step in (29). It also checks the
variant at ρ′ for the same split. The changed version
also succeeds for this input. This is a finite control
for an ordinary argument, with no certification of the
conditional loss.

## 44. A signed graph on one proof

**Result.** In any PTS a finite test on *one ordinary proof* suffices
for handling the conclusion. One may run it on a proof of a convertible
subject at a convertible type. At the failed open sorting B:q in §7
**every** such proof fails both directions of the test. The graph uses
applications and the lambda stores in §2. Its vertices are places in
the proof, even when all the rules use a single sort.

This is an alternative to the descent in §2. It uses handling from
[C014](../research/claims/C014.md), the neutral terms and candidates of
[C045](../research/claims/C045.md) and the signing idea of
[C033](../research/claims/C033.md). Here the comparison constraints
apply to a finite list of initially unknown predicates. There is no
test for equality of predicates.

**Predicates.** Use triples (Δ,m,T) with Δ R-valid. A future means
weakening to an R-valid extension, allowing fresh names. A candidate K

* contains only triples handling their requests,
* contains every such triple with neutral m (no reduction to a lambda),
* persists in futures and is invariant under conversion of either term.

Write ⊤ for handling and ⊥ for handling with neutral subject. These
are candidates. Use confluence for conversion of subjects and of types.
A reduction of a weakening pulls back to one before weakening, by
induction on the reduction. Thus handling persists by R weakening.
Intersections and unions of nonempty families, with ⊤ and ⊥ for the
respective empty cases, give a complete lattice under inclusion.
No typing of m is implicit in membership.

Write A ⇒ B for the candidate requiring handling and the following
implication in each future, writing m,T for their weakened forms.

    Πx:X.Y ≡ T sorted in D,    a:X in D,    a at X in A
                    imply     m a at Y[a/x] in B.

It is a candidate. Futures compose, conversion follows from the
definition and neutral application works as in C014. Indeed both
parts handle requests, the head stays neutral, and one joins the
domain assignments before applying the repaired terms. The arrow
reverses inclusion in A and preserves it in B.

**Constraints.** Use a decorated D proof as in §2. Keep a slot for
each subject occurrence and for each introduced variable. Use separate
slots unless explicitly identified. Certain slots are binary, written
p = (d,c), and require Kₚ = K_d ⇒ K_c. A comparison v ≤ w requires
K_v ⊆ K_w. Subscripts here name slots.

1. A variable has a comparison from the slot of its declaration to
   that occurrence. A weakening uses the corresponding older slots.
   A conversion keeps the slot of its first premise. Ordinary
   side proofs of validity and conversion targets need no constraints
   for this test.
2. Sorts and products give plain slots. Visit both fields of a
   product, using a fresh slot for the bound variable.
3. For λx:X.(b | Y) visit X, b and the stored proof of Y:q.
   The lambda's slot is binary (x,b), using the binder slot for x
   in b. In Y one may use a separate slot for x.
4. At f a with plain result slot r, add a new binary slot (a,r)
   and the comparison f ≤ (a,r). Letters naming subterms here stand
   for their slots.

Free variables receive declaration slots. It is harmless to impose
additional comparisons, or to reuse a labelled subtree with the same
constraints. An inclusion from a lower slot to a higher one will
always mean inclusion on **all** triples.

**Why a solution suffices.** Into any R-valid Δ substitute ordinary
D-typed images at each instantiated declaration. Require them to
belong at those types to the declaration candidates. Then the
substituted subject at its substituted type belongs to its slot.
In particular we can use the identity in an R-valid context. The
same argument works at the change of §7. The variables have ordinary
types at the old declarations by ordinary context conversion. They
handle those declarations by joining with the new ones and are neutral.

Prove the assertion by induction on the decorated proof. Lookups
use the comparison. Sorts are neutral with a weakened axiom.
Restrict images for weakening and use invariance for conversion.
At application the function has a sorted product type by ordinary
correctness and substitution. The extra binary slot admits the
function, and the implication for that slot gives exactly the claim.

For a product, repair the requested domain reduct at its precise sort
by induction. Extend by the repaired domain. Its fresh variable has
the unrepaired domain in D by conversion and lies in every candidate
there by lookup and neutrality. Older images weaken. Repair the
requested codomain there by induction and form the product. It stays
neutral. For the empty test of a lambda do the same for the domain.
Repair the requested body in this extension at a reduct V of the
instantiated Y. Ask the store induction for **that reduction**, using
the same fresh variable, which also fits any separate slot for x.
It gives W:q in R below V. Lower the body assignment to W and use
the original product rule to introduce the required lambda.

For its arrow implication move to the specified future. Project
convertibility of the two products onto domain and codomain. Convert
the given ordinary argument to the actual instantiated domain, sorted
by ordinary substitution. Its membership at that domain follows by
invariance. The body induction now gives membership in the indicated
result slot with this very argument substituted. Change back to the
tested return type and beta-expand the subject by invariance. This
uses no test of the store with a non-variable image of x.

**Finding a solution.** Start with the reflexive transitive closure
of the comparisons. Repeat transitivity and the following implications
until stable.

    (a,b) ≤ (c,d)    gives    c ≤ a    and    b ≤ d.

These are sufficient component requirements. We make no converse
inference about an arbitrary inclusion of predicates. On the same
finite set of slots make two directed graphs.

* For each binary p = (d,c) with p ≤ v, the lower graph has
  v → d with sign − and v → c with sign +.
* Use v ≤ p instead for the upper graph.

**Either** graph suffices if no directed cycle has an odd number of
minus signs. For the lower graph use the simultaneous equations

    Φ(K)_v = join of (K_d ⇒ K_c) over all binary (d,c) ≤ v.

For the upper graph take the meet over all binary (d,c) ≥ v.
Each output vector respects every comparison, even if its input
does not. At a fixed vector the component requirements now show
that each binary slot gets its own arrow. In the join case all
contributors are contained in that arrow, in the meet case they
contain it, and in both cases the arrow itself occurs by reflexivity.

To obtain a fixed vector take a strongly connected component with
no outgoing edge to another unsolved component. Sign its vertices
by parity along paths from one fixed vertex. Two paths agree by
appending a common return and splitting closed walks into cycles.
Order the negative coordinates by reverse inclusion. The equations
in this component then form a monotone map on a product of complete
lattices. The join of all vectors below their image is fixed. Indeed
it is below its image by monotonicity, so its image is among the
vectors joined. Substitute these values and continue with the other
components. This proves the test, including isolated slots.

**Back at the hidden product.** At the first failed introduction
of §7 the changed extension is R-valid and has a body assignment
V below B. Handling of B:q there would answer V at q and permit
introduction. Thus even a passing comparison graph on a convertible
representative in the old context is impossible. For the closed
loop itself one can test g i at e, or any convertible D proof.
A missing **future** R typing contradicts handling. A single reduct
lacking immediate R typing need not do so.

For a sufficient test of **immediate** weak recovery m:U with
T ↠ U in a given decorated D derivation m:T, require handling at every
introduction's B:q in its R-valid extension. This can use the
graph separately at each B, with all variables fixed. Start with
an R-valid context, or apply the same requirement to its declaration
sortings in order. Induct on the proof. Lookup and axioms are exact,
weakening extends by an exactly recovered sorting, formation has
literal sort premises, application joins the two domains, and
conversion joins the assignments. At introduction answer the
body assignment by the required handling, just as above. A bare
target sort now has its exact R judgment. For a different target
T include the same test on a D sorting of T, supplied by ordinary
correctness, to obtain the R premise of historical final expansion.
This last step cannot be inferred from handling of m alone.

**Controls.** In ★ write u = (λf:H.f H f) i. The products H and
H→H have sort e. The lookup gives f H:H→H, hence f H f:H.
Both u:H and u H i:H use only common rules. With separate
occurrences the shortest odd returns have the following lengths.
A dash means there is no such return.

| D proof | Slots | Lower | Upper |
| --- | ---: | ---: | ---: |
| u | 46 | 2 | – |
| u H i | 71 | 2 | 2 |
| §4 exact mismatch | 558 | – | – |
| Same, sharing equal proofs on the same free slots | 141 | 5 | 4 |
| §4 identity tower with sharing | 448 | 2 | 2 |
| §4 delayed agreement with sharing | 446 | 2 | 2 |

The [finite checker](../experiments/overnight-identity-r2/signed.py)
uses the D fixtures of §4. It verifies saturation, computes shortest
returns on vertices paired with parity and independently colours
each strongly connected component. It also tests a two-edge even
cycle before and after adding a conflicting sign. The table includes
both a multivalued system and a nonnormalizing input already settled
by §4. A pair of odd returns means **unknown**. Extra identifications
can turn a success into that answer.

## 45. Comparing only the changes of type

In §44 the test on u H i failed because it compared different
uses of a polymorphic function. Here is a test with **no comparisons**
for that example. It allows an assignment to depend on which
argument a function receives. The last part proves a limitation
that applies to every choice of labels.

### A rule for a given derivation

Keep the candidates of §44. Choose a nonempty finite set of labels.
Assign an expression a label by these rules.

* Assign labels to variables in the environment and fix a label for
  each sort.
* At application use a fixed function of the two labels.
* At a binder use a fixed function of the domain label and the
  table of body labels for **all** choices on the bound variable.
  Use separate functions for lambda and product if desired.

For each sort and each ordered pair of labels choose a candidate.
Give a variable both a label and an arbitrary candidate. Define
the interpretation [M] of an expression as a candidate.

* At a variable use its chosen candidate and at a sort its fixed one.
  At a lambda use ⊤.
* At f a use the chosen candidate of the ordered pair of labels
  of f and a, before computing the application's own label.
* At Πx:A.B use

      [A] ⇒ meet of [B] over all pairs (label,candidate) for x.

There is no circularity. The lattice of §44 was defined on syntax,
independently of this evaluation. Evaluating M[N/x] gives the same
label and candidate as evaluating M with the pair of N assigned to x.
The label assertion follows by structural induction, using the
same table entries beneath each binder. The candidate assertion
uses the label assertion at applications and identical quantifiers
beneath products. Neither assertion uses beta conversion.

**Theorem.** Take an ordinary decorated proof m:T. At each conversion
from X to Y require

    [X] ⊆ [Y] .                                                 (30)

As in §44 use just the subject proof at conversion, and omit validity
proofs for variables and weakenings. Use the chosen values of the free
variables and allow all values at surrounding proof binders. At a
lambda keep the proofs of the domain, body and stored sorting, as
before. With these comparisons the conclusion after any ordinary
substitution into an R-valid context belongs at its instantiated type
to [T], provided every image belongs at its instantiated declaration
to the interpretation of that declaration.

The **chosen pair** for a variable and the **membership required**
of its image are distinct. In a context x:A the pair determines how
to read x *in an expression*. Its image a has to be admitted by [A].
It need not be admitted by the candidate in the pair.

Prove the assertion by induction as in §44. At an application f a
the interpreted product gives its implication with [A] as domain.
Use in the meet the pair obtained by evaluating the *written* a.
Substitution gives [B[a/x]]. At a lambda the empty test uses the
domain, body and stored sorting proofs with a fresh neutral variable.
For the arrow implication take an ordinary admitted argument and
test **every** pair for the new variable. The argument already meets
the declaration requirement, independently of that pair. The body
induction proves exactly the required memberships. Sort and product
subjects remain neutral. At conversion change the actual type by
invariance and the candidate by (30). This proves the assertion.
The empty test still yields handling and §44 still explains the extra
tests for immediate recovery and final expansion.

There is a second way to end a branch. A subproof may be omitted if
its interpreted conclusion under all the required substitutions is
known separately. In particular, a **closed term at a sort** with
handling in the empty context suffices. Weaken it. It cannot reduce
to a lambda, since a response to that reduction would give an R
typing of a lambda at a sort, contrary to generation. Thus every
candidate admits it. Retain the written expression for computing
labels and comparison constraints, including when a conversion
depends on its computation.

### Projection inputs of §1

Use a normal common-rule proof E:e in Z as in §1, with

    zⱼ : Cⱼ → Yⱼ            Cⱼ = Π Z₍<ⱼ₎.Xⱼ
    qⱼ = λk:Cⱼ.k q₁ … qⱼ₋₁ .

Keep all the §1 typing, sorting and conversion hypotheses, in
particular Xⱼ(q) ≡ Yⱼ(q) in the previous supply. Choose just **one**
pair per zⱼ. A sufficient condition for E(q) to handle e is

    [Xⱼ] ⊆ [Yⱼ] in those previous pairs, for each j.               (31)

Prove the declaration memberships in order. Each qⱼ is normal and
has an R assignment convertible to the specialized declaration.
This gives its empty test by a join. In a future, take any admitted
ordinary input k in [Cⱼ]. By product injectivity and conversion put
it at Cⱼ. Apply it to the previous q's in order. At each step use
the previously proved membership and select the chosen pair of zᵢ
in the meet. The result belongs to [Xⱼ] at Xⱼ(q). By (31) it belongs
to [Yⱼ] at Yⱼ(q). The test at any convertible displayed product
follows by projection of conversion and invariance. The binder of
Cⱼ → Yⱼ is unused, so this is the entire implication for qⱼ.
Apply the theorem to E. In particular g i handles e by §1.
Nothing here asserts the R judgment of every individual reduct.

### A finite check of the comparisons

Call the outer part of a type a tree if, stopping at any application,
it consists of products, sorts and those application leaves. Any
syntax may occur *inside* the leaves. Such an interpretation depends
on free labels and the chosen table of candidates, and never on a
variable's candidate. Create a slot per used sort or pair of labels.
An application is its pair slot. A product is a slot with one domain
child d and an array of return children cₜ, one for each label t.
The array suffices because its entries are independent of the new
variable's candidate. Impose the comparisons (30) or (31) on these
slots. Identical types, even outside this grammar, can be skipped.

Use §44 with one modification. Replace the binary operation by

    K_d ⇒ meet over t of K_(cₜ).

In decomposition compare domains backwards and corresponding
return children forwards, for **every** t. Give each return edge
positive sign. The proof of §44 used only these variances and
therefore proves this version verbatim. A finite certificate by
either graph now supplies all the chosen candidates at once.

### A limit on both graph tests

**Without separately established branches**, the successful graph
tests in §§44–45 prove more than handling. In an R-valid context
under the identity substitution they imply the subject has a beta
normal form. This applies also to E(q) via (31) with the specified
normal projections.

To see this, replace handling throughout the candidate construction
by existence of a normal form of the subject, ignoring its assigned
type. This property persists under weakening and conversion.
Neutral application preserves it by normalizing both parts. The
same two graph arguments therefore construct solutions in the new
lattice. In the proof induction the empty test of a binder now just
normalizes its two fields under the appropriate ordinary images.
Adjoin a fresh variable at the original domain. Here is why
an R sorting of that domain is unnecessary.

For this second interpretation take **all D-valid contexts** as
worlds, with ordinary weakenings. The lattice and arrow proofs
are unchanged. The ordinary substitution supplies the sorting of
the instantiated domain in D. The fresh variable is normal and
neutral. The arrow test uses the same body induction as before.
For (31) normality gives the empty test of every qⱼ. This proves the
limit. The same conclusion holds if all omitted branches are also
justified in this second interpretation.

Thus no refinement of the labels alone in this test will cover
the nonnormalizing projections of §5. This argument concerns
the two *structural solvers*. Arbitrary solutions of the handling
inequalities need not transfer to the second lattice. Section 46
uses this distinction.

## 46. Two labels at the hidden product

Use ★, with e the unique sort. In the two-label test e and all
applications have label 0. A lambda takes the label of its body
when its parameter has label 1. A product takes one minus the
label of its domain. Compare with collapsing both labels to 0.
The candidate at an application can still depend on the labels of
both operands, even though the resulting label is always 0.

### Normal projection controls

Write I = λx:e.x. Start with u:e→e supplied by I, a projection
with X₁=Y₁=e. For the first example take

    P = e→e       Q = P→e         X = P→Q       Y = u P → u Q.

In the second example also take v:(Πu:(e→e).e)→e supplied by
λk:(Πu:(e→e).e).k I. Here X₂=Y₂=e. In context x:e use

    L = u x       P = L→L       Q = P→L       V(A) = v (λt:e→e.A)
    X = Πx:e.P→Q                Y = Πx:e.V(P) → V(Q).

In each example write Z for the prefix just built and C = ΠZ.X.
Extend Z by w:C→Y with projection λz:C.z q where q lists the
previous inputs. Use

    E = Πk:C.Πl:(Y→e). l (w k).

All generic premises are normal common-rule proofs. Applying
z to q gives the exact assignment X(q), which is R-sorted by
formation and the displayed applications. Thus the last projection
has R type C→X(q). Contracting the calls to u or v on the right
gives Y(q) ↠ X(q). The **expanded** assignment C→Y(q) is impossible
for the projection. By lookup and application inversion its return
must reduce from X(q). In the first example X(q) is normal. In
the second its only redexes are five disjoint I x calls, each of
which removes a redex and creates none. Y(q) contains two further
redexes at v's calls. This verifies the mismatch in both examples.

Use label 0 on u and 1 on v. The labels of P and Q are 1 and 0.
In both cases the two outer applications in the return of Y then
receive separate slots. In the dependent example, at either label
on x, u x uses a different row of the table from both calls to v.
The comparison [X] ⊆ [Y] passes (31). No comparison for E is needed.
For one label the two outer slots coincide. The reverse domain and
forward return comparisons force [Q] below that slot below [P] in
the constraint order. Since Q has domain P, the lower graph at P
already contains a negative self edge. Decomposition puts the leaf
of P below P, giving the upper graph a negative self edge too.

### A nonnormalizing first product in (22)

Write S for the closed identity tower of §4. It has R sort e and
handles e there. It has no beta normal form. Use E₀=J→J′, L₀=J→J
and r=λs:J.s from §40. Under p:E₀ and x:e put

    L = (λj:L₀.(λt:e.x) e) p
    P = S→L       Q = P→L       X = P→Q       Y = I P → I Q
    M = Πk:((X→Y)→e). k (λz:X.z)                 F = λx:e.M .

Use A=e in (22). Take both hidden products of §40 with this F,

    (λp:E₀.Πw:e.F (I w)) r        (λp:E₀.Πw:e.F w) r .

They have R sort e. Reduce the assignment of p to L₀, form X and Y,
and lower the assignment of k using Y ↠ X for the argument of
k. The lambda at z can use X→X. Finally reduce the domain E₀ to
L₀ in the outer function assignment to accept r. The two first
products have the displayed bodies with r for p. The same R argument
also types each first product directly using r:L₀.

Here is a different check of handling at each first product. In the D
proof of M with p replaced by r give the inner lambda X→Y by changing
the assignment of z from X to Y. The comparison is required at every
label of x. Use the closed sorting of S from §4 as a separately
established branch each time S occurs as a subject. Keep its written
syntax for labels. In particular S has an application at its root,
so P again has label 1 and Q label 0. Both S and L use row 0 of
the application table. I has label 1. Thus I P and I Q have separate
slots in row 1. These comparisons pass and §45 proves handling
of both products. The sole redex in I w can be retained or
contracted. None of this supplies a normal form. In the
k-declaration the annotation X retains a copy of S after contracting
the displayed outer calls. A normal form would normalize this copy,
contrary to §4 and confluence.

The [checker](../experiments/overnight-identity-r2/views.py) gives
the following counts. It rechecks the projection inputs and whole
calls, and independently checks ordinary typings and head paths
for both hidden products. It uses the earlier §4 proof of handling
as an input to the mathematical argument. It does not decide
handling by running the tower.

| Comparison | Slots with one label | Odd returns, lower and upper | Slots with two labels | Odd returns, lower and upper |
| --- | ---: | --- | ---: | --- |
| First projection example | 6 | 1, 1 | 7 | none |
| Dependent example | 7 | 1, 1 | 14 | none |
| First products with S | 7 | 1, 1 | 11 | none |

This last control uses a separate handling proof inside the test.
The remaining question is how to admit a computation that returns
to the **very sorting still being checked**. Treating it as a
separately solved branch would assume the missing conclusion.

## 47. Supplying a list of neutral arguments

This section gives a positive result for a hidden product with a
function as input. The function can directly call its parameter on
several arguments. A later argument's type may depend on earlier
ones. Neither the hidden product nor those arguments need have
normal forms. Section 48 isolates the cost of **one more** application.

Use any PTS and an R-valid Γ. All the following data except the
binder x and its body are in Γ. Take n ≥ 1 and write

    P = Πu₁:A₁.…Πuₙ:Aₙ.B        C = B[a₁,…,aₙ]      S = P → C
    q = λk:P.k a₁ … aₙ .

Assume every aᵢ is neutral, meaning that it has no lambda reduct.
Assume q handles S. In particular q need not be normal. Take X ≡ S
and a body b ordinarily typable under x:X. Assume that whenever

    X ↠ X₀     and     b ↠ b₀ ,

there are X₀ ↠ X₁ and b₀ ↠ b₁ with an R proof

    Γ,x:X₁ ⊢ b₁:T₁        where T₁ ≡ T                         (32)

for a fixed T in Γ,x:X. There is also a sorting version in which
T₁ is just required to be some sort, possibly different each time.

**Theorem.** If C has no product reduct then b[q/x] handles T[q/x].
In the sorting version every reduct of b[q/x] has a further
R-sorted reduct. No condition on the number of occurrences of x
is needed. The same conclusions hold if C has a normal form, even a
product, subject to this extra test. In each iterate of complete
development of b, starting with b, exclude both patterns

    (x d) v       and       x (λt₁:D₁.…λtⱼ:Dⱼ.x d)   for 0 ≤ j < n.   (33)

The test looks everywhere in the written term, including annotations,
with x free. It places no such restriction on assignments or stored
sortings. When C has no product reduct both exclusions follow
automatically. Indeed x d has only ordinary assignments convertible
to C by variable generation and projection of product conversion.
The first pattern would make it a function. In the second, peel the
j lambdas in an ordinary typing at a type convertible to P. The
body x d would have a type convertible to a remaining product.
Ordinary subject reduction applies at every iterate.

In particular suppose W is cofinally sorted and first exposes
Πx:X.b. Inverting sorted responses to the requests on that product
gives the sorting version of (32). If necessary start with an
ordinary sorting of W to type the original b. The theorem answers
the substitution test at this product. Similarly, if λx:X.b
handles Πx:X.T, inversion gives (32) and the conclusion gives
handling of its call on q. In both cases the R proofs required
by (32) compare changes **in the declaration as well as the body**.
R validity of one declaration alone would not give these responses.

The proof uses the development bounds of [C007](../research/claims/C007.md),
the translation method of [C087](../research/claims/C087.md) and the
endpoints of [C031](../research/claims/C031.md). The two difficulties
are that the inserted q calls its parameter, and that a new callback
can appear *after* asking for an R proof. We prepare only the
calls visible at the request. The later ones can stay uncontracted.

### Preparing the inputs, last first

Write d for one complete development. For neutral arguments we have

    d(V[a]) = (d V)[d a] .                                      (34)

No substituted variable can newly put a literal lambda in function
position in that round. This is the substitution calculation of
[C042](../research/claims/C042.md#1-reflecting-the-head), also for
several arguments. The same calculation holds at all later rounds.

There are two consequences of handling at q.

1. **C is cofinally sorted.** Given a request on C, continue it to
   some dⁱ C. Request the corresponding reduction in B inside P and
   all the dⁱ aⱼ in q. By (34) they give just dⁱ C on instantiation.
   A further R typing of this lambda sorts its introduction return
   under k. Every R assignment of the variable spine k on the new
   inputs is below the corresponding instance of the new B. This
   follows by inversion as in [C088 §1](../research/claims/C088.md#1-a-normal-call).
   Hence the sorted return reduces from dⁱ C. Strengthen away k,
   which cannot occur in this reduct.
2. **Two lists suffice.** Start below any prescribed finite
   developments of q. Obtain by handling an R-typed

       q⁺ = λk:P⁺.k a₁⁺ … aₙ⁺       at S⁺ below S.

   For active calls we can choose aᵢ⁺ ↠ cᵢ and generic reductions
   Aᵢ ↠ Gᵢ under the earlier formal parameters such that

       Γ ⊢R cᵢ : Gᵢ[c₁,…,cᵢ₋₁] .                              (35)

   The list on a bare copy of q⁺ can stay unchanged. There is no
   assumption that q⁺ keeps its typing if just that list changes.

For (35) work from i=n down to 1. Keep lower bounds on progress,
initially the requests aⱼ⁺. Request those reductions in q for all
remaining inputs. By handling and variable-spine inversion, the new
i-th argument cᵢ has an R assignment below Aᵢ instantiated with the
new earlier inputs. Continue that **assignment** to an iterate of
complete development of this instance. By (34) this is a generic
reduct Gᵢ applied to further reducts of those earlier inputs.
Require at least these reductions on them in the remaining steps.
Every later change to an earlier argument can be followed by
reduction of the i-th assignment. The term cᵢ stays fixed.
This finite backward induction proves (35). In particular, we do
not project a reduction in one copy of an argument to *all* its
copies until passing to a further reduct.

### Two translations on syntax

For any one of the above supplies define a translation R₀ on
expressions in Γ,x:X with additional local variables. It deletes
x by replacing it by the chosen lambda q⁺, and otherwise acts
structurally except at each **literal** x v. There put F₁(v).
The following recursion defines Fᵢ, with fresh names for the
earlier parameters already peeled from v.

* For i=n+1 put Fᵢ(v)=R₀(v).
* For i≤n, if v=λt:D.w and Gᵢ ↠ D in those earlier parameter
  names, put Fᵢ(v)=Fᵢ₊₁(w)[cᵢ/t]. In this comparison Gᵢ is
  weakened across x and the unrelated local variables. In particular
  D cannot use any of them.
* If i≤n and v=x, put Fᵢ(v)=cᵢ c₁ … cₙ cᵢ₊₁ … cₙ.
* Otherwise put Fᵢ(v)=R₀(v) cᵢ … cₙ. Stop peeling this prefix.

The special v=x case uses q⁺ applied to cᵢ. It replaces each
aⱼ⁺ by cⱼ after that contraction. All replacements under binders
use weakening. The recursion for a direct application visits its
proper argument first, and the recursion for a call either removes
a leading lambda or returns to the structural translation on that
argument.

Call this the **restricted** translation. In the **full**
translation use the same list in both places and allow every
leading lambda without the comparison on D. Write Hᵣ for the
full translation using dʳ q. This notation is local to this proof.

Both translations have the following raw properties for fixed data,
writing R₀ for either one.

    m[q⁺/x] ↠ R₀(m)
    R₀(m)[R₀(v)/y] ↠ R₀(m[v/y])
    m ↠ m′    implies    R₀(m) ↠ R₀(m′).                         (36)

Here y is an additional variable, absent from the data of the supply.
For the first property use R₀(v) cᵢ … cₙ ↠ Fᵢ(v) for i≤n, by
contracting the chosen prefix. At x v first contract q⁺ on the
translated argument and reduce the copies of its inputs. For
substitution use simultaneous structural induction with the
corresponding statement for each Fᵢ. An allowed annotation stays
allowed as y does not occur in the weakened Gᵢ. A newly allowed
lambda or a new occurrence of x is handled by the first calculation.
Substitution commutes with the substitutions of the cᵢ, which use
none of these local names. For the last property use the same
induction on a single step. Under an allowed lambda the annotation
can only move further down, and a previously unpeeled term may now
allow more contractions. At an original beta redex contract and
use the substitution property. These arguments also show that
further reductions of the supplied terms in the **full** translation
give a reduct, keeping the source expression fixed.

### Following a request far enough

For m=dʳ b we have

    d(Hᵣ(m)) ↠ Hᵣ₊₁(d m).                                       (37)

Prove this by induction on m and on the prefixes consumed in Fᵢ.
At a literal x, developing its image gives the next image.
At an ordinary redex use the induction on both parts and the
second property in (36). At a non-redex other than x v, the
translated operator cannot become a literal lambda unless it was
a direct x d. Pattern (33) rules that case out. Now develop the
two children and allow a new x v contraction if needed.

For x v follow F₁. Each peeled lambda uses (34) on the result for
its body, so we can follow the induction there. At a bare x with
remaining inputs the new head cᵢ is neutral, so development acts
on the components. At a stop with nonempty input list and v
neither a lambda nor x, the translation of v cannot be a literal
lambda. The only other possibility is v=x d after fewer than n
leading lambdas, the second forbidden pattern. Develop the
components and, if d v now allows more of the prefix to contract,
do so. At the end of the list just use the structural induction.
This proves (37) without any test on later *typing* repairs.

Given an arbitrary request below b[q/x], join it with H₀(b) and
continue to a sufficiently late complete development of H₀(b).
By (37) its endpoint reduces further to Hᵣ(dʳ b) for some r.
Here we use preservation of multistep reduction by complete
development. For one parallel step M ⇒ N we have N ⇒ d M by
the triangle property, hence d M ⇒ d N by the same property.

Choose q⁺,c,G as above starting below dʳ q. Use all leading
lambdas without a comparison, but keep the original list at bare
copies of q⁺ and c at activated calls. This intermediate
translation is a reduct of Hᵣ(dʳ b), by reducing the copies
of the inputs independently in the recursion. The proof of (36)
works with this choice because aᵢ⁺ ↠ cᵢ.

In dʳ b consider every x v. For each of the first n leading
lambdas of v, its annotation Dᵢ is convertible to the corresponding
Aᵢ under the earlier binders. This is ordinary generation and
projection of product conversion, since the assignment of x
is convertible to S. Reduce Dᵢ to a common reduct with Gᵢ,
**before** substituting for x. Do this for the outermost of
the selected annotation positions. They are disjoint. Each
replacement comes from Gᵢ, so no replaced annotation still
contains x. Any selected positions inside it have disappeared.
Elsewhere an annotation change cannot change a surrounding
operator or expose a new leading lambda. Call the result b₀.
By (36) for the all-allowed choice we can move the reply down
to its translation of b₀. This is now exactly R₀(b₀) for the
restricted translation. No beta expansion of a computed term
is being used.

Choose X₀ below both X and S⁺. In the normal-form case choose
its return to be the normal form N of C, by reducing that field
further. Apply (32) to X₀,b₀. The restricted translation takes
the request further to R₀(b₁). The new calls in b₁ need not
have prepared annotations. It remains to type this term.

### Typing the restricted translation

In the normal-form case we translate R judgments at their exact
translated assignments. In the no-product case allow a change
at the end of a product prefix as in C031. More explicitly, pick
**for each conclusion** an endpoint Y below C with an R sort in
Γ. Use [C031's relation](../research/claims/C031.md#2-keeping-the-new-declaration-available)
from the translated expected type to the actual assignment, with
Y weakened across the new local context. It keeps identical
terms, allows a term convertible to Y to be replaced by Y,
allows a reduction to a literal sort, and passes through product
returns with unchanged domain. Such a Y exists by the cofinal
sorting above and cannot reduce to a product.

Here are the precise facts used from C031. The relation implies
conversion, projects forward along a reduction of the expected
type by lowering the actual assignment, and preserves the
identical domain of any displayed expected product. Substitution
for the newest local variable preserves it because the endpoint
does not use that variable. At a previously R-sorted expected
type, the actual side can be lowered to a related type with
**that very sort**. This last fact uses the two-sort comparison
of C031 and does not require functionality.

Translate the judgments of the returned R proof in Γ,x:X₁,
translating each younger declaration in order. Prove the claim
by R induction with an R-valid translated context. At x use q⁺
by S⁺ ↠ X₁. Other lookups are exact, including the younger ones.
Proofs confined to Γ are unchanged. Axioms and weakening are
immediate. For formation, the literal input sorts are exact after
assignment reduction. For introduction use the translated product
sorting at its exact sort. Use the endpoint from the body to
restore its return at the required sort by C031, then carry the
same endpoint back outside the binder. At an ordinary application
use only the function's endpoint. The argument is typed at a
convertible assignment. Join it with the domain, retaining the
return. Instantiate the relation and project along the second
reduction of (36) for the required assignment. At assignment
reduction use (36) and project again. In the exact case these
steps need just ordinary reductions of the assignment.

At x v the induction gives R₀(v) at a type convertible to P.
We claim F₁(v) has an R assignment convertible to C. Follow
the finite prefix one input at a time, maintaining an assignment
convertible to the remaining product or final return specialized
with the inputs so far.

* When stopping, apply the remaining cᵢ in order. At each product
  join domains by (35) and leave the return alone.
* When peeling, after the earlier substitutions the translated
  lambda has annotation D[c₁,…,cᵢ₋₁]. By the comparison with
  Gᵢ this annotation used no x or extra local variables. Thus
  (35) supplies cᵢ at that exact annotation by reduction.
  Invert the lambda's R typing and substitute cᵢ in its actual
  body proof. Product conversion gives the required return up
  to conversion. This works even when the annotation and the
  product in use have different domains.
* At a residual x with inputs left, the function is q⁺. Every
  R assignment of q⁺ is convertible to S by lambda inversion
  and the lookup spine of k. Consequently the current domain
  is convertible to P and the next return to C. The term cᵢ
  can therefore take the full list c₁,…,cₙ by domain joins,
  giving a result at a type convertible to C. Append the
  remaining inputs by the same rule.

In the normal-form case lower that last assignment to N.
Every assignment of the original x v was already N by the
choice of X₀ and variable inversion, so this is exact. In the
no-product case join the last assignment with the weakening
of C. The common reduct comes from Γ because it reduces from
that weakening. Continue in Γ to an R-sorted Y using cofinal
sorting of C. Lower to its weakening. The translation of the
original assignment of x v is convertible to Y, giving the
required endpoint relation. This is why the argument can use
a different Y at each call without choosing any uniform stage.

The proof now types R₀(b₁) at an assignment convertible to
T[q/x] by (36), or at the returned literal sort. A last join
in the first case gives the requested assignment reduction.
This completes the theorem.

A one-thread Lean stdin check using the existing
[Pair](../formal/FrontierResearch/Pair.lean) import proved
the peeling step for arbitrary specifications. From
R(λt:D.w):U, U ≡ Πt:A.B, R a:X and X ↠ D it obtains
R w[a/t]:V with V ≡ B[a/t]. It uses
[lambda generation](../formal/FrontierResearch/Repair.lean#L64-L66),
a product join and exact substitution. The axiom report was
`propext`, `Quot.sound`. The theorem of this section is an
ordinary draft argument.

## 48. The next call of the same selector

In ★, or with the new e of Ω⁺, take the H,i,G of §1. Use

    P = e→G       S = P→G       q = λk:P.k e .

Here q is closed, normal and has exact R type S. In §47 the
argument e is neutral, n=1 and C=G is a normal product. Since
P and G are distinct normal types, x (x d) is impossible in any
ordinary reduct under x:S. Indeed the inner x d has type G up to
conversion and the outer call requires P. So **just the first
pattern** in (33) needs checking. In particular if the source
body is normal, the test only inspects its syntax once.

**Positive direction.** For any b with (32) at X=S, ordinary
typing and no (x d) v in the indicated developments, §47 gives
handling of b[q/x]. An R proof of a normal body under x:S gives
(32) immediately. This includes proofs using x with two inputs
inside **computed assignments**. Only their required R typings
are used in the restricted translation. For example, under x:S
and with a normal d:P take

    Πk:(Πt:G.e→t i). Πl:((e→((x d) i))→e). l (λu:e.k (x d) e) .

Here the type of the final inner call can be (x d) i.
This displayed term would violate the guard through the annotation
of l, even though the displayed lambda alone would pass it.
One may instead use just λu:e.k (x d) e in a context with k
older than x. The extra use of x is then only in its assignment.
For instance take d=λv:e.g with g as below, and weaken it.
The declaration of k has sort e since t i:e under t:G.
The lambda has R type e→((x d) i) there. No part of §47
asserts that this assignment handles its own sorting.

**Sharpness for handling.** Keeping this **same q and same S**,
allow one occurrence of the excluded pattern. For each closed
normal g of R type G put

    D = λv:e.g        b = x D i
    V = (λx:S.Πw:e.b) q          ⇝   Πw:e.q D i .                (38)

There is one x and it has two arguments. All operands in the
generic body are normal. D:P, x D:G and b:e use only R. The
products and the outer lambda use e:e and (e,e,e). Hence V:e
and even its first product have R sort e. The latter uses exact
substitution. The exposed body reduces to g i in two steps.
The following statements are equivalent for this g.

1. V handles e.
2. Its first product handles e.
3. g i handles e.

Use invariance of handling to compare V to Πw:e.g i. For 3 to 1
weaken the returned R sorting and form the product. For 1 to 3
ask for any reduction of the body and invert a sorted response.
The domain is literally e. Discharge w by e. The returned
body reduct also has D sort e by ordinary subject reduction.
Hence its R sort must be e by the one-sort table or the
[Joint isolation argument of C099](../research/claims/C099.md).
Here one needs the two typings of the **body**. The output sort
of the product alone would not determine its second input in Ω⁺.

By §1 even the particular g's supplied by the normal projection
certificates suffice for the universal question in Ω⁺ and
separately for ★. For the converse, EP and ordinary subject
reduction give exact R:e at each reduct of each g i. At that
literal target both allowed endings require an R proof at e.
Conversely a request with no answer gives a D-typed reduct
at e with no R proof at e, excluding both endings. This concerns
handling, **not** absence of every R typing of the first product
in (38). It adds no solution to the printed question.

### Checks on the two directions

The [selector check](../experiments/overnight-identity-r2/selector.py)
uses the following small instance in ★. Here I is the identity at e.

    a = I e          u:ΠT:e.T         h:e→a
    P = Πw:e.(w→w)→w                 q = λk:P.k a h
    x:P→a            D = λw:a.λz:(I w→w).z (u w)
    b = (λf:P.x f) D .

Both inputs are neutral. The assignment e→a of h is a reduct of
a→a. But w→w is normal, so **no** earlier reduction of that
generic domain gives this mixed instance when w is replaced by a.
Continuing to e→e and taking e in the first slot solves (35).
The control keeps a at a bare q while using e at an active call.
It checks the translation on eight reducts of b, all twelve
single steps between them and the development comparison. Both
annotations of D have to change before the two calls can be
peeled at the indicated templates. The script constructs selected
positive R proofs, using only joins for application domains.

For a nonnormalizing version, independently of the finite search,
add F:e→e to the older context. Replace the last w of P by
B(w)=F (w→T₀), for T₀ the §4 identity tower. Use
C=B(a), q with this new P, and replace the terminal z (u w)
in D by u (B(w)). The calls k a h and x D still type by
domain joins. The same argument works at any reduct of q
or after independent reductions of the declarations and b
in (32), with a small qualification about the tower. First
continue each affected copy to an R-sorted reduct by §4.
Their convertible assignments suffice at applications. In D
the application of u yields exactly the written B(w) with
its chosen tower copy, so the introduction can use that
sorted assignment. In b a surviving call to x always has
the return from x's current declaration, which itself has
an R sort after repairing its tower. Thus (32) holds at C
and q handles P→C. The variable F prevents a product at C.
The tower prevents a normal form there. This illustrates
why a normal-form hypothesis on C in the first case would
be restrictive.

For a negative control on (37), take g=λt:H.t e e in (38).
The full translation of the normal b is g i. Developing it gives
i e e, which cannot reduce back to g i. Thus (37) fails even
on a normal, ordinarily typed source when the second call is
allowed. The checker still obtains R sort e at all six reducts
of q D i. A failed comparison gives no loss of typing.

## 49. Three steps in an arbitrary context

Here is a reduction of the **full historical question** to a
normal open function with just one use of p:H. The context is
R-valid. Its declarations may have no normal forms. The last
step changes a fixed declaration from [C107](../research/claims/C107.md).
The body of the function has no other redex at any point. An extra
normal argument lets the [§7](#7-a-smaller-place-to-check-in-the-original-r-proof)
obstruction occur at the **second** computed product in the type of
a variable application.

Work in Ω⁺ for universal EP, or separately ★ for EP in ★.
Recall H,i,G from §1. Write I(T)=λx:T.x. Put

    B    = ΠT:e.(T→e)→T→e
    ρ_p  = λT:e.λF:T→e.λx:T. F (p T x)
    ρ_i  = ρ_p[i/p]
    ρ′   = λT:e.λF:T→e.λx:T. F (I(T) x)
    ρ    = λT:e.λF:T→e.λx:T. F x
    J(r) = Πl:(B→e). l r .

These four operators have R type B, the first under p:H.
All four declarations have R sort e. Only the argument of F
changes. Consider these two assertions, universally quantified
over R-valid Δ.

* For any normal g:G in R in Δ of the form λp:H.Πh:J(ρ_p).b,
  with p absent from b, the normal form of g i has an R type.
* In Δ,h:J(ρ′), suppose m=λd:e.h l a e has an R type.
  Then in Δ,h:J(ρ) the same m has an R type. Here l:B→e and
  K:e are closed normal R inputs. The first bound variable of l
  occurs just once. The normal a:K→e in Δ is typed by R and
  has the form λk:K.k c₁ … cₙ v₁ … vₘ. The c's are closed
  normal terms. The v's are exactly the variables of Δ, once
  each, in order. Neither l nor a refers to h or d.

**Each assertion is equivalent to EP** in the indicated sense.
In the first assertion one may even restrict b to h l₂ a m, for m
as in the second assertion and l₂ satisfying the same conditions
as l. The assignment of g i starts at e. It takes exactly three
single steps to reach normal form. The only possible first step
supplies i, and then the inner argument goes i T x → I(T) x → x.
In the second assertion the extra argument a comes **after** l.
The bound of [C108](../research/claims/C108.md) concerns the
comparison with no such input.

**Easy implications.** Under EP, ordinary subject reduction
gives a D proof at e for the first endpoint, so it has R sort e.
For the second test ordinary context conversion applies since the
two declarations are sorted and convertible. Postponement gives
an R assignment. In both cases EP supplies an R proof with the
same subject, irrespective of the allowed ending.

### Building both tests from failure

Use [C095](../research/claims/C095.md), specifically
[markedUniversal and markedSingle](../formal/FrontierResearch/SingleChangeCriterion.lean#L51-L72)
with lower bound zero. By
[AtBoundary](../formal/FrontierResearch/SingleChangeBoundary.lean#L21-L32)
we have a normal R-valid telescope Z,y:A with Z ⊢R A:q,
a normal E of R sort e in Z,y:A, and a
[block substitution](../formal/FrontierResearch/NormalTelescopeBlocks.lean#L13-L34)
σ from Z into an R-valid Γ. Its oldest images are closed normal
terms. Its last images are all variables of Γ in order. Each image
has an R assignment convertible to its specialized declaration.
There are Y,X,U such that

    Γ ⊢R Y:s              Y ≡ Aσ
    Aσ ↠ X                Γ ⊢R X:t
    E[σ,y] ↠ U(y)         Γ,y:X ⊢R U(y):t′
    E[σ,y] has no R-sorted reduct in Γ,y:Y .                     (39)

The two middle lines follow by inverting the provided R-sorted
reduct of (Πy:A.E)σ. We need neither equality of t and s nor an
R assignment of y at X in Γ,y:Y.

Make the following definitions with fresh binders.

    V = e→A                 K = ΠZ.Πz:V.e
    Δ = Γ,v:(e→Y)           a = λk:K.k σ v
    D₁(M) = e→M             D₂(M) = (e→M)→e
    fⱼ = λu:V. Dⱼ(E[u e/y])
    lⱼ = λr:B. Πs:(K→e). s (λZ.λz:V. r V fⱼ z)
    m = λd:e.h l₁ a e       b = h l₂ a m
    g = λp:H. Πh:J(ρ_p).b .                                      (40)

The notation k σ means the list of applications in declaration order.
V and K have sort e by the mixed rules. All these displayed terms
are normal. In particular u e is neutral and has the exact type A.
So the inner substitution in fⱼ is normal and R-typed. The lambda
supplied to s has type K, giving lⱼ:B→e. The only occurrence of r
is the head of r V fⱼ z. At each argument of k in a, join the actual
assignment and the requested domain. Reduce only that domain of the
function product, retaining the return. This gives a:K→e, also at the
last argument since e→Y ≡ Vσ. The only use of a nonclosed input in
(40) outside the displayed binders is through the arguments of k.

**Before the last step.** With h:J(ρ_p), h lⱼ has assignment
lⱼ ρ_p. Expose the product on s, then apply a. Reducing the assignment
feeds σ and v to the lambda in (40). The resulting type reduces to

    Dⱼ(E[σ,(p (Vσ) v) e]) ↠ Dⱼ(U(M))       M = (p (e→X) v) e .

Indeed use (39) under substitution and reduce the occurrences of
Vσ separately. The argument v can be accepted at p (e→X) by
joining e→Y with e→X in the **input** alone. Thus M has exact
R type X, and U(M) has R sort t′ by exact substitution. This
sorts e→U(M) at e. It is the R assignment needed to introduce
m, and h l₂ a accepts m at that assignment. Consequently b:e,
then g:G, in R. The same calculation with I(e→X) in place of
p (e→X) proves the result under J(ρ′). Under J(ρ_i) use exact
substitution of i. Thus both steps preceding the last one
actually preserve R sort e.

**After the last step.** With h:J(ρ), the weak-head path of
l₁ ρ reaches the product on s. Substituting a in its body gives

    a (λZ.λz:V. ρ V f₁ z)   ⇝   e→E[σ,v e] .                      (41)

Here ⇝ stops at the first product. Every R assignment of
h l₁ a e reduces **from** E[σ,v e]. To see this, invert from
the outside back to h. Its assignment reduces from J(ρ).
Substituting l₁ into that codomain gives the bound l₁ ρ for
the next assignment. Every product reduct of this bound reduces
from its first weak-head product by
[head factorization](../formal/FrontierResearch/TwinStream.lean#L42-L49).
Substitute a and repeat at (41), then substitute e in the unused
binder. The argument allows all intermediate assignment reductions,
including ones underneath a binder before supplying its input.

If m had any R type, lambda inversion would supply an R sorting
of such an assignment under d:e. Substitute e for d and
[drop h](../formal/FrontierResearch/Thin.lean#L118-L131), since the
bound E[σ,v e] is weakened from Δ. In Γ,y:Y substitute λ_:e.y
for v **at exactly e→Y**. We would obtain an R-sorted reduct of
E[σ,(λ_:e.y) e]. To get a contradiction to (39), use the
[unwrap walk](../formal/FrontierResearch/NormalLossLift.lean#L17-L44)
to E[σ,y]. Its discarded argument has literal domain e. By
[projection and sorting along the walk](../formal/FrontierResearch/PrefixCalls.lean#L42-L68)
the competing sorted reduct walks to an R-sorted reduct of E[σ,y].
Ordinary confluence alone would lack that last R sorting.

This excludes every R type of m. Any R proof of b requires one,
by application inversion. Product inversion now excludes every R
type of the normal endpoint Πh:J(ρ).b. Ordinary subject reduction
still gives D at e. Both the direct ending and the final historical
expansion require R at e, since e cannot reduce further. This proves
both equivalences. No failing instance is assumed to exist, and
the [printed question](../research/claims/C001.md) is separate.

### Checks and limits

The [finite control](../experiments/overnight-identity-r2/openinput.py)
uses ★ with Z=(j:e→e,w:e), A=j w, Γ=(t:e), σ=(I(e),t),
X=I(e) t and E=Πb:(A→e).b y. It takes Y=t or Y=(λu:e.t) e.
Neither Y reduces to X, even though they are convertible. The
checker constructs R proofs at all four states, checks every
single step, and computes the two weak-head paths of lengths
one and eight for both views before and after the change. These
positive controls omit the loss premise of (39).

There is also a positive instance with a declaration having no
normal form. In ★ use the closed normal g₀:G from §5 and take
Z=(j:G,w:H), A=j w, σ=(g₀,i), Γ empty, X=g₀ i and Y=T₀
from that section. Keep the same E. Now X ↠ Y and both have
R sort e. In Δ the product E[σ,v e] has R sort e by joining
the input domain X with Y in the call to b. This types m at
the last stage as well. The sole declaration e→Y in Δ has no
normal form. Normality of g places no such condition on Δ.

A single-thread Lean stdin check with the existing
[Pair](../formal/FrontierResearch/Pair.lean) and
[TwinStream](../formal/FrontierResearch/TwinStream.lean) imports
proved the two-product bound for an arbitrary PTS. Given lookup
h:Πl:A.C, C[l] ⇝ Πs:X.Y and Y[a] ⇝ Πd:Z.U, an R assignment T
of h l a b implies U[b] ↠ T. The axiom report for this lemma was
`propext`, `Quot.sound`. The construction and both equivalences
are draft mathematical arguments.

## 50. A function at a generic type

**Extension of §47 to function arguments.** Work in any PTS.
Use all the hypotheses there for either conclusion except the
neutrality of the list. Assume also ordinary typings of P at
a sort and q at S in Γ. Replace neutrality by the following
condition, separately for each i.

    If Aᵢ has a product reduct in its generic prefix,
    then aᵢ has no lambda reduct.                                (42)

In particular aᵢ can be a function, even when its assignment
after the earlier inputs is a product. Only the **generic**
declaration matters. The condition applies to the whole
telescope, with no order or length bound.

### Proof

An ordinarily typed expression cannot contain a call to a free
variable whose declaration has no product reduct. Otherwise
application and variable generation at that occurrence would
give a product convertible to a weakening of the declaration.
Join at a product, then undo the weakening. The argument covers
occurrences in annotations and under further binders, and it
applies again after any ordinary reduction.

Consequently (34) still holds for simultaneous substitution into
**ordinarily typed** expressions in the generic prefix. The only
new root contraction that substitution can add to one complete
development is at an operator that was a variable and is now a
literal lambda. This is ruled out by (42) and the preceding
observation. An old root contraction uses the substitution law.
Iterate using ordinary subject reduction of the generic expression
and neutrality of all reducts of the other images. This proves
(34) for each Aᵢ and B in §47, hence all the preparation of
the inputs, including (35).

Here are the extra details needed at (37). The raw comparisons
(36) do not require neutrality. Use the **full** translation in
(37). On a direct call x v peel the longest prefix of at most n
lambdas of v, say j, leaving w. Let c be the current list of
images, given by the chosen developments of q. Write L for
the full translation at this stage. Before plugging any of
these j arguments, the ordinary type of each peeled variable tᵢ
is convertible to Aᵢ. This follows by generation at x, product
comparison and then generation down the lambdas. It stays true
when replacing x by the current q image. In particular L(w)
is ordinarily typed in the substituted context by (36), exact
ordinary substitution and ordinary subject reduction. Its
context still contains t₁,…,tⱼ as **variables**.

* If j=n or w is not x, the answer of the recursion is
  L(w)[c₁,…,cⱼ] applied to the remaining list. By (42) the
  substitution of these j images commutes with development
  on L(w). Indeed each tᵢ that can be called still has a
  type convertible to its generic Aᵢ. Apply the induction
  hypothesis to w.
* With j<n and w different from x, the head L(w)[c₁,…,cⱼ]
  of the remaining applications cannot be a lambda. Before
  substitution, w is neither a lambda nor a direct x d by
  (33). The translation is structural at its root. The one
  extra possibility is w=tᵢ. This would give tᵢ a product
  type already **before** supplying the prefix, hence cᵢ
  is neutral by (42). Thus development acts on the separate
  components. If more lambdas become available on the right,
  contract them there as in §47.
* With j<n and w=x the answer has head cⱼ₊₁. Here the
  remaining product before supplying the prefix is convertible
  to S. Its first domain Aⱼ₊₁ is therefore convertible to P,
  itself a product since n≥1. Hence cⱼ₊₁ is neutral too.

These cases give (37). No assumption about heads in a later
R proof is needed. Preparation of the annotations, the
restricted translation and the R induction in §47 now apply
unchanged. This proves both versions, including exact handling
at a prescribed type when (32) is supplied.

A single-thread Lean stdin test proved the typed version of
(34) in every PTS. Given D(m:T), require a non-lambda image
for every lookup with a product reduct. Then
d(mσ)=(d m)[dσ]. This one-step lemma requires no typing of
the images and permits lambda reducts of an image provided
it is currently a non-lambda in those positions. It uses
[ordinary generation](../formal/FrontierResearch/Uniqueness.lean#L10-L46)
and the calculation of [devSub](../formal/FrontierResearch/NormalReturnShape.lean#L81-L111).
The axiom report was `propext`, `Quot.sound`. The extension
of (37) and the full theorem are ordinary proofs.

### Exchange the last two inputs

In Ω⁺ or ★ set

    P = ΠT:e.T→H→e               S = P→e
    q₀ = λk:P.k H i h            q₁ = λk:P.k H h i               (43)

in the one-variable context h:H. Both are normal with R type
S by exact application. For q₀, (42) holds. The generic
declaration of the second input is T. The third input h
stays neutral. Thus §47 gives cofinal sorting after supplying
q₀ to **any** hidden product in that test. There is no guard
(33) to check since the return is e.

The same universal sorting conclusion for q₁ in this same
context is equivalent to historical EP, with the usual choice
between universal EP and EP in ★. In the forward direction
use any closed normal g:G of §1 and put

    d = λT:e.λz:T.g              b = x d           x:S .

Here d:P. The generic product Πx:S.b is normal and has R sort e.
The instance q₁ d reduces to g i. An R-sorted response to any
request below g i can be strengthened past h, or one can supply
i exactly for h. Its sort is e by the ordinary typing at e and
[C099](../research/claims/C099.md) or the single-sort table.
This gives the handling test of §1. One can also first hide the
body as (λx:S.Πu:e.b) q₁ as in (38). Conversely EP gives the
sorting conclusion by ordinary substitution, ordinary subject
reduction and the two historical endings at a sort.

For a control keep the same P but let the last body in d be
λu:H.(λj:H.j e e) u. The first development exposes u e e.
For q₁, (37) now asks a proper reduct of i e e to reduce
back to i e e. With q₀ the corresponding head h stays put.
The [script](../experiments/overnight-identity-r2/protected.py)
also keeps z in a return Πf:T→e.f z, and repeats both runs
with H in the argument list delayed to I(e) H. Across these
two example bodies it checks 14 and 16 distinct substituted
terms for the two original lists, 27 and 29 after delay. All
receive R sort e. The failure concerns the comparison of
developments only.

## 51. Giving the list and accepting the list

Assume e:e and the mixed rules, in any PTS. Use an R-valid
base Γ, a finite telescope Z making Γ,Z ordinary valid, and
a list a in Γ giving an ordinary substitution for Z. Its entries
need have no R typings. Put

    P = ΠZ.e              S = P→e              q = λk:P.k a .

A list after an operator denotes successive applications.
For clarity take Z nonempty. Consider the assertion

    L(Z,a)    For every E ordinarily sorted in Γ,Z,
              cofinal R sorting of ΠZ.E in Γ implies
              cofinal R sorting of E[a] in Γ.                     (44)

Only some sort is required at each answer. Valid convertible
declarations give the same test by ordinary context conversion
and invariance of cofinal sorting under conversion.

**Theorem.** The list and its function q satisfy

    L(Z,a)    iff    L((x:S),q).                                  (45)

If P is cofinally sorted, the following are also equivalent to (44).

1. For every d:P in D that handles P, q d handles e.
2. For every f:S→e in D that handles S→e, f q handles e.

All contexts in the two quantifiers are exactly Γ. No upper
or lower test on the functions is needed. The result lets us
move a question about a hidden product from the function to its
arguments or back. In particular it allows functions as entries
of the list. A consequence below gives **two fixed closed
normal functions** that differ only by a permutation of inputs.

### Proof of (45)

Cofinal sorting of ΠZ.E implies that of P. After any request
on the declarations get an R-sorted response for ΠZ.E and
peel its products to obtain an R-valid further telescope.
Close e over it with the mixed rules. Conversely this ability
to find an R-valid telescope below any request follows from
cofinal sorting of P. The same condition is equivalent to
cofinal sorting of S by product inversion and formation.
If it fails both conditions in (45) hold vacuously on their
respective tests. Assume it holds.

Suppose first that (44) holds. Let Πx:S.b meet the premise
of the unary test. In Γ,Z use

    r = λk:P.k Z            E = e→b[r/x] .

Here k Z uses just the variables of Z. This E has a D sort.
We show that ΠZ.E is cofinally sorted. Given a request,
choose an R-valid Z′ below the requested declarations using
P. In Γ,Z′ the very same r has ordinary type S and handles S.
For any reduction inside r, the only changes are to the
annotation P. Continue it to an R-sorted ΠZ″.e. Supply the
variables of Z′ in order to k by joining domains. At each
step the two declarations reduce from the same one in Z.
This returns e, giving the lambda at (ΠZ″.e)→e in R.

Weaken the original product test on b to Γ,Z′. Cofinality
survives weakening because any reduction out of a weakening
lifts from the original expression. By §47 at r on these
neutral inputs, b[r/x] is cofinally sorted there. This gives
a reply to the body part of our request on ΠZ.E. Wrap with
the unused e binder and close over Z′, using the mixed rules.
Apply (44). We get cofinal sorting of e→b[q/x]. Invert a
response at any requested body and substitute e for the
unused variable. This proves the unary test.

Conversely let ΠZ.E meet the premise of (44) and put

    d = λZ.e→E              b = x d    under x:S .

Then d:P in D and d handles P. Indeed any request on d can
be made on ΠZ.E. Invert its R-sorted response and use the
mixed rules to sort the last e→E′ at e. Rebuild the lambdas
at the corresponding reduct of P. Thus Πx:S.b is cofinally
sorted. On a request choose an R-sorted P′→e for x and an
R-typed d′ at P″ independently. Join P′ with P″ for the
application, keeping e as return. The unary test gives
cofinal sorting of q d, which reduces to e→E[a].
Remove the unused binder as before. This proves (45).

### Proof for the two application tests

We use one fact about a neutral input. Suppose f and a are
ordinary at Πx:X.B and X respectively and handle those types.
If a has no lambda reduct then f a handles B[a/x]. If f also
has no lambda reduct, repair the two components and join their
domains. Otherwise take a lambda reduct λx:Y.w of f. Ordinary
generation gives Y ≡ X. A reduction request on w[a/x] can
be continued to (dⁿ w)[dⁿ a/x] by (34), writing d here for
complete development. Repair dⁿ a and join its assignment
with Y at Y₀. Now ask handling of f at λx:Y₀.dⁿ w. Invert
the returned R lambda typing. Its annotation is below Y₀,
so the chosen argument can be substituted exactly. Its body
assignment after substitution is convertible to B[a/x] by
product comparison and the reductions of a. Join once at the
end. This proves the fact since handling is invariant under
conversion.

Assume (44) and let d:P handle P. In any R-valid Z′ reducing
from Z, d applied to those variables handles e. Weaken d
and apply the fact successively. Each variable has an R
assignment below the required declaration. Thus

    ΠZ.Πk:(e→e). k (d Z)

is cofinally sorted. As in the forward proof above, first
repair the declarations using P, then solve the request on
d Z there. Apply (44) to get cofinal sorting of
Πk:(e→e). k (d a). Since k has normal declaration, inversion
forces an R proof at **exactly e** for the argument of k.
Remove k, for instance by supplying I(e). This gives handling
of d a, hence of q d. No uniqueness of sorts was used.

For the converse take d=λZ.e→E from the reverse proof of
(45). Test 1 gives handling of q d, hence (44). This establishes
test 1 for any list. Apply it to the one-entry list q at S.
Its test asks for handling of (λk:S→e.k q) f, equivalently
of f q. Use (45) and cofinal sorting of S→e. This gives test 2.

### Composition and the closed comparison

If L(Z,a) and L(W[a],c) hold, so does L((Z,W),(a,c)) for
ordinary data as in (44). First put an unused e binder around
the final body E in ΠZ.ΠW.E. This preserves cofinal sorting
by inverting responses and reclosing at sort e. Also ΠW.(e→E)
now has a D sort in Γ,Z. Apply the two assertions in order
and remove the dummy binder. This argument works even if the
original rules would prevent forming ΠW.E at the original
declarations.

When A handles e, v handles A and both have those ordinary
typings, we always have

    L((T:e,z:T),(A,v)) .                                         (46)

Indeed neither generic declaration exposes a product. For a
request on E[A,v], the typed (34) of §50 lets us continue to
(dⁿ E)[dⁿ A,dⁿ v]. First repair v. Then repair A below both
the prescribed development and the returned assignment of v
using a join. This gives exact R images for T,z. A response
to the request on the generic E uses the original declarations
since they are normal. Substitute exactly. This proves (46)
even if v can expose lambdas of unbounded complexity.

In Ω⁺ or ★ now take **closed** terms in the empty base.

    D = G→e                   c = λg:G.g i         j = λg:G.e
    P = ΠT:e.T→D→e            S = P→e
    q₀ = λk:P.k D c j         q₁ = λk:P.k D j c .

Both functions are normal and have R type S. For q₀, (46)
handles D,c. The last argument j passes
[C087 Ready](../research/claims/C087.md) since it has normal
annotation and returns a constant. By composition and (45),
q₀ passes the unary test and **both** application tests.
In particular every handled d:P yields handling of q₀ d,
and every handled f:S→e yields handling of f q₀.

For q₁ each of these three conclusions is equivalent to the
corresponding historical EP. To see necessity use test 1 on

    d_g = λT:e.λz:T.λu:D.u g

for a closed normal g:G of §1. This is normal with R type P.
After five head contractions q₁ d_g reaches g i. Thus the
tests recover the whole handling question. Conversely EP
gives the two application tests by ordinary typing and
subject reduction at e. The same argument with one entry
shows that **c alone** at D would already test all of EP,
since c g contracts to g i. In q₀ the generic z:T can hold
this very c without passing that test on c alone.

The [closed controls](../experiments/overnight-identity-r2/protected.py)
take g=λt:H.t e e. They check the five-step paths to e
and g i respectively. The full reduction graphs have six
and nine vertices, all at e in R. This example checks the
positions and the typings. It supplies no failing loop.

## 52. Keeping the assignments of the projections sorted

**A representation without a closed-instance assumption.** Use
e:e and (s,e,e),(e,s,e) for all s. This section strengthens
the invariant in [C088 §§2–3](../research/claims/C088.md#2-a-change-of-type-in-normal-syntax).
Its [existing representation theorem](../formal/FrontierResearch/NormalTelescopeRepresentation.lean#L45-L50)
assumes a sorted-reduct test for arbitrary closed instances.
Here we construct particular instances that already have R
sortings. There is no claim that these sortings survive arbitrary
reductions. We will use the result to test the actual assignment
at the hidden product, even if that assignment has no R-sorted
reduct. For the related result giving an R expansion of the
subject and assignment in an R-valid context see
[C109](../research/claims/C109.md#theorem) and
[UpperCallExpansion](../formal/FrontierResearch/UpperCallExpansion.lean).
The additional structure used below includes normal generic
syntax and uniformity in the actual local inputs.

Take any ordinary judgment Γ ⊢D m:T. There are a normal telescope
Z of parameters, closed normal actuals q of the projection form
in §1, and a normal telescope Δ of locals over Z with the names
of Γ. Write M,X for normal expressions in Z,Δ. The output has

    Z,Δ ⊢R M:X                 Δ[q] ↠ Γ  entry by entry
    M[q] ↠ m                   X[q] ↠ T .                         (47)

Here [q] leaves all local variables free. The generic proofs
are N proofs of §1. Each parameter has a normal declaration
with sort e and each actual has an R type convertible to the
prescribed instance. For a literal T=s choose X=s literally.

Here is the additional property. Work in **any** R-valid Λ.
Supply the variables of Δ with terms v in Λ, in order. Require
for each an R assignment convertible to its declaration with
q and the earlier v supplied. These inputs need not be normal
or handle their types. Then

    Λ ⊢R M[q,v] : X[q,v] .                                        (48)

Each declaration in Δ has an indicated R sort in its generic
prefix. It keeps that very sort under all these supplies to
its prefix. Unless T is a literal sort with no axiom, X also
has an indicated R sort and keeps it under all supplies.
Call this property of a sorting **uniformity** here. In
particular Δ[q] is R-valid, by introducing its own variables
one at a time. When Γ itself is R-valid, its variables are
also an allowed supply by (47). The stronger assertion (48)
concerns the **new syntax**, which can have many more redexes
than m.

### The projection and the extra copy

First suppose Δ has the stated property. In Z,Δ take normal
N judgments

    b:B        B:p        Y:r        B[q] ≡ Y[q]

with uniformity for B:p and Y:r. Form

    V = ΠΔ.Π_:e.B        U = ΠΔ.Π_:e.Y        C = ΠZ.V
    W = λZ.λΔ.λ_:e.b .

These are the [closures of C088](../formal/FrontierResearch/NormalTelescopeClosure.lean#L14-L36).
The products have sort e, and W:C. Crucially

    ⊢R V[q] : e .                                                 (49)

Indeed Δ[q] is R-valid. Apply uniformity of B with its variables,
then close with the dummy and telescope by the mixed rules.
This is exactly where [castClosed](../formal/FrontierResearch/NormalTelescopeCast.lean#L16-L35)
previously used the test to obtain **a reduct** of V[q].

Insert c:C→U at the end of Z, before the locals, and give it

    q_c = λF:C.F q       :       C→V[q] .

Use [domain joins](../formal/FrontierResearch/NormalTelescopeSupply.lean#L47-L56)
at F and keep every return as written. Each qᵢ is accepted
at an assignment convertible to its prescribed instance.
Thus F q has assignment V[q] and (49) permits introduction.
The chosen type converts to C→U[q]. The new actual is closed
and normal. In the generic context replace b with

    b* = c W Δ e      :      Y .                                  (50)

This is normal with a variable head and an N proof. Under
q,q_c,v it reduces to b[q,v] by supplying the actuals and
locals to W. Before any such contractions it has R assignment
**B[q,v]**. Indeed q_c W has assignment V[q], so apply it to
v by the same domain joins and then to e. This calculation
uses only the generic proof of b:B to type W. It does not
assume (48) for b.

When B and Y differ, the input type B[q,v] of this change
need not reduce to Y[q,v]. To require (48) apply (50) once
more to b*:Y with both its old and new type equal to Y.
This second projection has its own W, abstracting over all
parameters including c. Now its assignment is **exactly**
Y[q,v]. It still reduces through the first expression to
b[q,v]. This is a finite operation. It needs (49) for Y,
already part of the hypotheses. We will also use just a
single copy of (50) with identical types.

### Induction, including the top sorts

As in C088 use [ordinary enrichment](../formal/FrontierResearch/NormalTelescopeEnriched.lean#L140)
to include domain and codomain sortings with their rule at both
application and abstraction. Prove (47)–(48) for an existing
representation Z,Δ of Γ satisfying the declaration conditions,
allowing extension of Z and q. Always insert parameters **before**
Δ. Earlier expressions weaken to the resulting context.
Their instances are unchanged, so all earlier uniformity
statements persist. Compose these extensions when using several
induction hypotheses.

We use two elementary facts.

* Uniform sortings of A and B in their respective prefixes give
  a uniform sorting of Πx:A.B with the indicated rule. After an
  arbitrary local supply, first sort A. Extend the target at
  that very instance, weaken the older inputs and use the
  fresh variable for the last input of B.
* If B has a uniform sorting under x:A and an expression a has
  an R assignment convertible to A after every local supply,
  then B[a/x] keeps that sorting. Append the supplied instance
  of a to the list. This is a statement about the **hypothesis
  on B**, not substitution into an arbitrary R proof of B.

A representative at a sortable assignment can be moved to a
prescribed normal type Y with uniform sorting whenever the two
assignments agree by conversion after q. Use (50) twice. Thus
the new subject has a variable head and satisfies (48).
If the original assignment T is a literal s with an axiom,
finish at literal s in this way whenever necessary. The
literal has its axiom in every valid context. If s has no
axiom, no ordinarily sorted expression is convertible to it.
Otherwise confluence, ordinary subject reduction and generation
at s would supply an axiom.

* **Axiom and product.** Keep the axiom. For a product take
  the represented domain at the indicated sort and add it as
  a local declaration. Take the represented codomain at the
  indicated sort. Use the first fact. This proves (48) at
  the output sort even when it has no axiom.
* **Variable and weakening.** The represented lookup X has
  a uniform sorting by the condition on Δ. When supplying
  locals, the actual image of the variable might have only
  a convertible assignment. Apply (50) with B=Y=X. That
  makes (48) exact. If a literal sort is requested finish
  as above. Weakening restricts the supply to the earlier
  prefix and keeps the earlier generic expression.
* **Abstraction.** Take represented domain A and codomain B
  with uniform sortings by the induction at literal sorts.
  Represent the body under the local x:A, and change it to B.
  The old and requested assignments agree after q by their
  reductions to the ordinary codomain. The old assignment
  cannot be an unsorted literal since that codomain has
  an ordinary sort. Introduce with the product Πx:A.B in
  the generic proof. This product has a uniform sorting by
  the first fact. For (48) use the new body at the fresh
  variable of the supplied domain and the same product rule.
* **Application.** Represent the two formation premises as
  above. Change the represented function and argument to
  Πx:A.B and A respectively. Again their old assignments
  are sortable since the ordinary types have sortings.
  Write f,a for the changed terms. Both have variable heads,
  so f a and B[a/x] are normal. Generic exact substitution
  sorts the latter in N since a is neutral. Its uniformity
  follows from the second fact above. Apply the two exact
  conclusions (48) at the supplied product and its domain.
  This gives (48) for f a at B[a/x]. Substitution into the
  two reductions in (47) gives the assignment reduction.
  If the ordinary result is a literal sort, it has an axiom
  by ordinary substitution in the codomain sorting.
* **Conversion.** Represent the target sorting and move the
  represented subject to its new type by the two copies of
  (50). Conversion between the instances follows from (47)
  and ordinary conversion. An unsorted literal source is
  impossible as above.

No other case can produce a literal sort without an axiom
except propagation by weakening. The simple starting context
is empty. Build any given Γ in order, applying the just proved
relative result to the ordinary sort of each declaration and
adjoining the result as a local. This supplies the representation
needed at the start of (47). The proof gives the same projections
as §1 with the stronger conclusion that **every** projection
can keep its full source return, without an early exit to a
failed closed-instance test.

### Tests of the invariant

A one-thread Lean stdin check using
[Regular](../formal/FrontierResearch/Regular.lean#L26-L48) proved
the second fact about B[a/x] for arbitrary PTSs. The hypothesis
quantifies over R-valid targets and substitutions with a
convertible R assignment at each lookup. The argument may
have a different compatible assignment at each substitution.
The output keeps the specified sort of B. The axiom report
was `propext`, `Quot.sound`. This checks the composition of
the supplies, not existence of the representation.

The [finite example](../experiments/overnight-identity-r2/projection.py)
uses sorts e,p,t, the required mixed rules, axioms e:e, e:t,
p:t, and extra rules (e,t,t),(t,t,t). There is no axiom for t.
Take D=e→e, z:D→D with actual I(D), and

    X(z) = z (λr:e.e) e              Y(z) = z (λr:e.r) e .

In the single local u:X(z) move u to Y(z). The two closed
instances of X,Y both normalize to e and neither reduces to
the other. Supply u by a variable at e, which cannot take
X(I(D)) as an exact assignment. The first projection gives
the X assignment. Every assignment at this first projection
applied to W, the variable and e reduces from that X instance,
by lambda generation and variable-spine inversion at F.
Hence the change to Y really needs more than reduction of
this assignment. The second copy gives Y exactly. In the
example it reduces to the first in five head steps, then to
the input variable in four.

For the dependent result put B(w)=(Πk:Y→e.k w)→p. The checker
types the first and second answers as inputs to a variable
at Πw:Y.B(w), joining the domain where necessary. In both
cases the exact returned B has sort t as well as e. The
control p→p uses only t as output. No type for t is assumed.

## 53. A normal test of an arbitrary assigned type

Fix any specification with the mixed rules at e as in §52.
The previous result lets us use a **normal** test even when
there is no known R sorting of any reduct of the type we are
testing. This gives a way to turn any failed application of
two handled terms into a failure at the literal e, keeping
the argument fixed.

### A single observation

Let Θ ⊢D T:s. From (47) take parameters Z, their closed normal
actuals q, locals Δ and the normal representative T′ of T.
Define the closed normal Q and the expression O by

    Q = ΠZ.ΠΔ.Πw:T′.e
    O(v,b) = Πk:Q. k q v b .                                     (51)

Here v has as many entries as Θ. The last binder in Q is legal
even if s has no axiom, since T′:s is available in N.
We have Q:e in R. Fix an R-valid Γ. In this section a compatible
assignment for a term means an R assignment convertible to the
one requested. A list requires each term at its declaration
with the earlier inputs substituted. No reduction of the
supplied term is allowed in this definition.

**Exact test.** For any v,b in Γ the following are equivalent.

* O(v,b) has any R typing.
* O(v,b) has R sort e.
* The list v has compatible assignments at Θ and b has one
  at T[v].

For the last implication to the second, apply k to q by domain
joins. Continue with v and b in order. Each exposed domain
reduces to the one requested by (47), also after substituting
the previous actuals. Keep each codomain and obtain e. Form the
product. Conversely invert it. Starting at the declaration Q,
each assignment of the variable application reduces from the
return after the written inputs so far. Indeed at each application
invert the previous product reduction, substitute the written
argument into the resulting codomain reduction, then compose with
the last assignment reduction. Thus each argument assignment is
convertible to the indicated domain. Drop k separately on each
argument by [strengthening](../formal/FrontierResearch/Thin.lean#L118-L131).
All these subjects are weakenings. The earlier domain comparisons
continue to hold after renaming down. This proves the equivalence.

**Cofinal test.** O(v,b) is cofinally sorted if and only if every
entry of v handles its type in the list and b handles T[v].
It is then cofinally sorted at e itself. In fact the reducts are
exactly O(v′,b′) with independent reductions in v and b. The
head stays k and Q,q are normal. Request a reduction in one
entry at a time to prove necessity, using the exact test and a
last assignment join. For sufficiency choose the responses to
all requests independently. Their types stay convertible when
the earlier entries reduce, and the exact test applies again.

This recovers an assignment up to a final join. There is no
inference here from the assignment to an R sorting of that
assignment. That difference matters at §7.

### What a positive answer at a hidden product gives

Keep Z,a as in (44), locally renaming the parameters of (51)
when needed. Let W be any additional telescope. Assume ordinary
validity of Γ,Z,W, with ordinary b:T and T:s there. Require this
condition on Z,W,b in Γ.

    After every reduction of the declarations and b there
    are further reductions to R-valid Γ,Z′,W′ and b′ with
    an R assignment convertible to T.                            (52)

Only Z,W move in the context. The variables keep their names.
This is the simultaneous version of (32). There is no request
on T and no R sorting hypothesis on it.

**Theorem.** L(Z,a) is equivalent to preservation of (52) upon
substituting a for Z, for every W,b,T as above. The conclusion
of (52) now concerns W[a],b[a],T[a] with the same fixed Γ.

In (51) take Θ to be Γ,Z,W. Use as v all its variables, in
order. By (52) and the exact test, ΠZ.ΠW.O(v,b) is cofinally
sorted. Indeed first take the requested reductions of the
declarations and b. At a response, lookup gives all variables
compatible assignments since their declarations have only
reduced. The resulting product over W and Z can be formed at
e. All ordinary premises of (44) hold by application and
formation in D. Apply (44) to ΠW.O(v,b). In the result,
ask for arbitrary reductions on W[a] and b[a]. The variable
list for Z has become a separate copy of a. Further reductions
of it do not affect any of the conversions. Invert a sorted
response through W and use the exact test again. This is the
required (52).

Conversely take ΠZ.E as in (44), W empty, b=e→E and T=e.
Inverting responses and using the dummy binder gives (52)
with its exact assignment e. The same property after supplying
a gives cofinal sorting of E[a] by inversion and substitution
of e for the unused variable. This proves the theorem.

We did need a D sorting of T in the forward statement to
introduce w in Q. The proof covers every ordinary application
return, by ordinary regularity at the function product and
substitution at its codomain. A prescribed untyped top sort
as T is outside this statement. The reverse direction needs
no such sorting at the sort of E.

### Control

The [test](../experiments/overnight-identity-r2/observe.py)
keeps the table, X,Y and the first projection of §52. In u:e
take T(u)=Πl:(e→e).l u. Use Δ with u:X and represent T by
Πl:(Y→e).l b* with b* the first changed u. The script checks
the reduction after both closed inputs and the local variable.
In t:e,m:T(t) supply I(e) t for u and I(T(t)) m for the last
input of (51). The four independent choices of reduction all
give R sort e. Giving t for both entries would require its
assignment e to convert to a product. Giving m for both would
require the reverse. Variable generation excludes both.
The control exercises the exact distinction, with no inference
of impossibility from the limited proof generator.

## 54. Applications with arbitrary returns

Here are consequences of §§51–53 for the fixed test in #137.
Use the same mixed rules and R-valid Γ. A term that handles
a type throughout this section also has that type in D. Use
ordinary product typings with an ordinary sorting of the
product. No cofinal sorting of a return type is implicit.

**Giving arguments.** Let ΠZ.e be cofinally sorted and let a
be an ordinary supply for Z. Then L(Z,a) is equivalent to

    For any handled d:ΠZ.T, the application d a handles T[a].       (53)

For necessity take b=d Z in (52), with W empty. After a request
on the declarations use ΠZ.e to choose R-valid Z′ below the
request. Weaken d there. Each fresh variable handles the domain
required of it since its actual declaration reduces from that
domain. Apply the neutral input fact of §51 to all of them,
in order, obtaining handling of d Z at T. This answers any
request on the body there, hence proves (52). The return T
has an ordinary sorting by formation. By §53 we obtain (53).
For sufficiency use T=e and test 1 of §51.

**A probe that works for each individual argument.** In the
single-input case let f handle Πx:A.B. Fix Q and O in (51) for
Γ,x:A ⊢D B:s, using Γ also to denote its list of variables.
The following one function works uniformly for **every**
ordinary c:A in Γ.

    d_f = λx:A. O((Γ,x), f x)         : A→e
    d_f c handles e   iff   c handles A and f c handles B[c/x].   (54)

Indeed contract at the root. The cofinal test of §53 applies
and the variables in Γ already handle their declarations.
This direction needs no hypothesis on A beyond ordinary sorting.
If A is cofinally sorted then d_f handles A→e. For any reduction
in its annotation, choose an R-sorted A′ below that request.
Under x:A′, f x handles B by the neutral input fact. The
observation handles e by §53. Choose an R proof at e below
the requested body, then introduce at A′→e. If f itself is
a lambda, one can instead use its own annotation and its body
in (54), with B the corresponding introduction codomain.
This version is normal for a normal lambda.

In particular suppose f and c handle their types, but f c fails.
Then f must have a lambda reduct by
[neutral application](../formal/FrontierResearch/Spines.lean#L98-L116).
The annotation of this lambda is cofinally sorted, by requesting
its reductions and inverting the R responses of f. The annotation
is convertible to A, so d_f handles A→e. The same **argument** c
now fails with a handled function at a single literal return e.
One can request a losing reduct of f c in just the last position
of (51). Every later R typing would provide an assignment for
a further reduct, contradicting the choice. The reduct in this
test has ordinary sort e and fails both historical endings.

### Supplying a function

A converse direction of use is stronger. Let A be cofinally
sorted in Γ and L((x:A),f) hold for ordinary f:A. Follow **any
finite list of handled arguments** v in this context. At each
step choose an ordinarily sorted product convertible to the
current type, give the argument at its domain and continue at
the instantiated return. Write T for the final return, A for
the empty list. Then

    f v handles T          and          L((y:T), f v) holds.     (55)

Neither the intermediate return types nor T need be cofinally
sorted. There is no condition on the list as a simultaneous
substitution.

For proof take b=x v under x:A. After any request on A choose
an R-sorted A′ further down. In Γ,x:A′ the variable x handles
A. Each successive application still has a neutral operator.
It handles its type by [Spines.neutralStep](../formal/FrontierResearch/Spines.lean#L98-L116),
using the given handling proofs weakened from Γ. This gives
(52) for b, so §53 gives the first conclusion.

If T is not cofinally sorted the second test holds vacuously
by product inversion. Otherwise let d:T→e handle that type.
Repeat the argument with b=d (x v). Here x v is neutral and
handles T, hence b handles e in every chosen extension by
the neutral **input** fact. Again (52) and §53 give handling
of d (f v) at e. Apply (53) at the single input f v, with
return e sufficient by §51. This gives the second conclusion.

Taking the empty list in (55) shows that no separate handling
assumption on f is needed. In the first direction a handled
input c satisfying L((x:A),c) can be used in **every** handled
function with domain A, even if A is not cofinally sorted.
When cofinal sorting fails, the function must be neutral by
the annotation argument in (54). Use neutral application. In
(55) the
cofinal premise at the initial type A matters to the proof.

**Implication for the identity.** The simultaneous substitution
(T:e,z:T) ↦ (H,i) satisfies (53) by (46). In contrast, a positive
single-input test at H for i would already give all the closed
g i tests by (53). It would even follow from the single-input
test at H→H for I(H), by applying (55) to the handled argument i
and using conversion. The converse of each universal claim in
Ω⁺ or ★ follows by EP. Thus one may deliver i as a function
argument at a variable type without deciding its use at a
concrete type. Passing a third argument to the result of a
merely handled function still needs justification. Taking that
function to be i itself, followed by G,g,i, gives exactly this
obstruction.

## 55. A predicate that accepts every handled list

The empty list in (55) matters. There is a fixed closed normal F
with these properties, using the mixed rules at e.

* In every R-valid context F handles its type. It satisfies
  **both** conclusions of (55) on every **nonempty** list.
  In particular it belongs to the lower class of
  [C033](../research/claims/C033.md#2-two-classes-of-arguments).
* In Ω⁺, requiring the L conclusion also at the empty list, even
  just in contexts v:W with W closed of R sort e, is equivalent
  to historical EP for all specifications. In ★ the same holds
  for historical EP in ★.

No separation follows unless EP fails. Here is the predicate.

    P = ΠT:e.T→e                   τ(A,z) = Πk:((e→A)→e). k (λd:e.z)
    B(A) = λz:A.τ(A,z)             F = λT:e.B(T) : P .             (56)

Bound variables are fresh. In particular d is unused. Formation
and introduction give the displayed typing in R. Both P and
F are normal. The first argument can be any handled A:e.
The resulting annotation on z need no longer be normal, so
the first test of [C087](../research/claims/C087.md) does not
apply to F. Neither argument is used in function position.

### As an operator

Use the ordinary typings required in §54 throughout. F A reduces
to B(A), which handles A→e. After a request in the two copies
of A, join them and use handling to choose a common R-sorted
A′:e. Type B(A′) directly. For v handling A the full call
reduces to τ(A,v), which handles e. After requests in v and A
repair v, then choose a common reduct A′ of its assignment and
the requested A with A′:e in R. Type the lambda at e→A′ by
reducing the assignment of the repaired v. Form the product.
There cannot be a third argument. Indeed successive ordinary
product comparisons always give returns convertible to A→e
and e. Handling is invariant under conversion. This proves
the operator assertion even after any allowed renaming, since
F,P are closed. Every upper argument of C033 handles its type
by its zero-input test, giving the lower-class assertion.

At the full call the L conclusion follows from
test 1 of §51 at the single type e. Its argument τ(A,v)
has no lambda reduct, so the neutral input fact applies.

At one input we prove L((x:A→e),B(A)), **without any normal
form assumption** on A. Use a translation T_A that replaces
x by B(A), and x u by τ(A,T_A(u)). Elsewhere translate
structurally. The pattern uses literal x. As in (36)–(37),

    b[B(A)/x] ↠ T_A(b)
    T_A(b)[T_A(u)/y] ↠ T_A(b[u/y])                    (y distinct from x)
    b ↠ b′   implies   T_A(b) ↠ T_A(b′)
    d(T_A(b)) ↠ T_{d A}(d b) .

Here y is also fresh for A. For the first two lines induct on
b. A newly exposed x call takes one step. An old x call simply
transports the reduction of its argument under the dummy binder.
For the third line use the second at an old redex, with the
same extra step if reduction exposes x at the head. For the
last line an application which was neither a redex nor an x
call keeps a non-lambda operator under translation. Develop
both children, contract a new x call if necessary, and use
the second line at old redexes. At x u itself development
just goes inside A and T_A(u), since k stays neutral. At
bare x use d(B(A))=B(d A).

Suppose Πx:(A→e).b is cofinally sorted. Join a request on
b[B(A)/x] with T_A(b). By [C007](../research/claims/C007.md)
and the last line we can reach T_{dʳ A}(dʳ b) for some r.
Choose A* below dʳ A with R sort e. Changing the parameter
to A* is by reduction in all its copies. Now request

    Πx:(A*→e).dʳ b .

Obtain an R-sorted response Πx:(L→e).b₁ with A* ↠ L. We
claim that translating its body proof by T_{A*} gives **the
exact translated assignment** in R, removing x and translating
every later declaration. Induct on the proof. At x use
B(A*):A*→e and lower to L→e. For a literal call x u the
product used must be U→e with L ↠ U, by variable inversion.
Thus the translated input has assignment U. L and U are weakenings
of data from the base context, since reductions of a weakening
lift. Choose U ↠ V of R sort e by handling of A. Introduce
λd:e.T_{A*}(u) at e→V. Lower k's domain from e→A* to e→V,
keeping its return e. Thus the translated call has the exact
sort e. All other rules use the induction hypotheses, the
second line for application and the third for assignment
reduction. This gives the required R sorting of T_{A*}(b₁),
which lies below the request. This proves L, hence also L at
F A by conversion of the instance.

### As an argument

Work in Ω⁺ or ★ and assume the corresponding EP fails. We
only need the following data from §13.

    ⊢R W:e         W ⇀* e→N              N has no R-typed reduct
    ⊢R g:G         g closed normal       M = g i ↠ N .

Here G=H→e as before. To see this directly, take h:D ⊢R c:e
and the unary identity a from [C106](../research/claims/C106.md#a-single-development).
Put N=c[a/h] and W=(λh:D.e→c) a. Lower the domain to D₀ for a.
The loss of every sort at N excludes every R typing as in §13.
Apply (47) to the ordinary N:e to get Z ⊢R E:e and closed q
with E[q] ↠ N. With K=ΠZ.e take

    g = λs:H.s (K→e) (λk:K.k q) (λZ.E) .

Successive domain joins give this normal g its displayed R type.
This use of (47) avoids any case split on intermediate casts.

In Γ=v:W we have v e:N by R, but λd:e.v e has **no** R
typing by §13. Introduce one function, normal and using its
argument once.

    J_p = Πj:G.Πw:H.Πz:(e→j w).Πr:(e→e). r (p (j w) (z e))
    l₁ = λs:e.e→s                 l₂ = λs:e.(e→s)→e
    m = λd:e.h g i v l₁ e        b = h g i v l₂ m
    D_g = λp:P.Πh:J_p.b          : P→e .                          (57)

The application D_g F takes exactly three steps to normal
form, with one redex at each step. After the first step the
only changes are in the last argument to r. Here are all four
generic expressions, starting in the original D_g.

    p (j w) (z e)        F (j w) (z e)
    B(j w) (z e)         τ(j w,z e) .

Each has R sort e under its generic declarations. In particular
z e has exactly type j w. For the **first three**, specialize
j,w,z to g,i,v and call the resulting expression R₀. It
still has R sort e. Indeed M:e in R, so lower the domain
M to N to accept v e, even at B(M). Then h g i accepts v
by lowering e→M to e→N. After l₁ or l₂ the assignment
reduces to e→R₀ or (e→R₀)→e respectively. This gives m:e→R₀
and b:e in R. Close the product and, for the first case, the
function. Thus D_g has its stated R type, and D_g F and its
first two reducts have R sort e.

At the last state suppose any R typing exists. Invert through
the product and the spine of b to the introduction of m.
Every R assignment to h g i v l₁ e is below τ(M,v e).
Indeed variable spine inversion through l₁ gives an assignment
below l₁ τ(M,v e). Its first product is e→τ(M,v e), so
[C068](../research/claims/C068.md#which-product-is-relevant)
gives the assertion even if the proof uses another path to
a product. Thus the introduction sorts a reduct of τ(M,v e)
under h and d. Only the domain of k could have changed, since
k (λd:e.v e) is normal. Product and application inversion give
an R typing of λd:e.v e. Drop k,h and the outer dummy by
[strengthening](../formal/FrontierResearch/Thin.lean#L118-L131).
This contradicts §13.

The last state has ordinary sort e by subject reduction. Both
historical endings there require R sort e since e is literal.
Consequently D_g handles P→e and F handles P, but D_g F
fails, contradicting L((p:P),F) by §51. In the other direction
EP gives L immediately by ordinary substitution, reduction
and EP at literal sorts. This proves the equivalence. In this
conditional failure D_g cannot be upper in C033, since F is
lower. Neither the polarity assertion nor the calculation
produces a failure of EP.

The special feature of §7 here is that the generic argument
has **exactly** the required type even at the final contraction.
The problem is visible only in a specialized assignment of h.
The proof for B(A) as a separate input used handling of A
precisely there. M has an R sorting but would fail handling.

### Controls

[The small examples](../experiments/overnight-identity-r2/predicate.py)
use g=λp:H.p e e and take N=e or N=I(e) e. They check the
three forced steps, every state and specialized assignment,
and all four reducts of τ(M,v e). All endpoints succeed since
these N have sorted futures. A direct call with A=I(e) e
and v:e checks all eight states while v lacks the exact
assignment A.

A targeted Lean 4.33.1 stdin check with existing imports
(`Thin` and `ExtraArgument.Fixed.Normal`) proved the extraction
used above in any specification. For any normal m, any R
typing of any reduct of Πk:A.k m with k fresh gives an R
typing of m in the base context. It used product projection,
normality of the application, codomain inversion,
`Pair.appInv` and `Thin.drop`. The specialization to λd:e.v e
reported `propext` and `Quot.sound`. This tests that implication
only. The equivalence and the translation above are paper proofs.

## 56. Exactly which inputs need a sorted assignment

Here is a finite test on an **open proof**. It tells us exactly
what needs repair in a family of hidden products. In particular
testing just the written lambda bodies can miss the only
obstruction. Testing every inferred type can invent one.

Use the mixed rules at e. Choose n ≥ 1 and an N proof as in §1

    Z ⊢ E:e       Z = T₁:e,z₁:T₁, … ,Tₙ:e,zₙ:Tₙ .                 (58)

All syntax in these common rules is normal, including the
assignments. There is no conversion or assignment reduction in
this proof. In particular none of the displayed parameters can
be used as an operator. This holds throughout the proof, in
later local declarations too. The target Γ need only be R-valid.
Take simultaneous images θ in Γ, allowing open inputs,

    Tᵢ ↦ Aᵢ     zᵢ ↦ uᵢ     Aᵢ:e, uᵢ:Vᵢ in R, Vᵢ ≡ Aᵢ .

No sorting or handling of Vᵢ is assumed. This includes a call
uᵢ=v e with v's product hidden in a declaration. Eθ has ordinary
sort e by conversion and substitution.

### Which branches to inspect

Use the decoration of §2. At a lambda λx:D.b include D, b and
the **proof of the introduction codomain B** under x:D. This
last branch is called stored. Extract D and B from the product
proof. Visit both written children of an application or product.
Stop at variables and sorts. Omit weakening, transporting the
decoration along the weakening. In particular at an application
do **not** visit its inferred type merely because it is inferred.

* Mark i whenever a visited lambda has immediate body zᵢ.
* A mark is written if the path takes no stored edge. All others
  are stored. A position can have both kinds of witness in a
  proof. Keep the strongest request for that input.

Ask for the following, only at marked indices. Here a sorted
assignment means **both** judgments on the right.

    written     uᵢ:U, U:e in R, U ≡ Aᵢ
    stored      uᵢ ↠ w, w:U, U:e in R, U ≡ Aᵢ .                    (59)

A written mark also meets the stored request if it succeeds.

**Theorem.** Conditions (59) suffice for Γ ⊢R Eθ:e. Conversely
any R typing of Eθ requires all the indicated witnesses if
each marked uᵢ has a variable head and e is isolated for
[Joint](../research/claims/C026.md#computing-the-test), as in
Ω⁺ and ★. Thus in that case they are necessary and sufficient
even if the requested conclusion is just *some* R typing.
For some R-typed **reduct** of Eθ, make all requests stored.

The necessity proof works more generally. In any such mixed
system with arbitrary uᵢ, any typing forces the witnesses with
U **of some R sort**, dropping U ≡ Aᵢ. An R typing of any
reduct still forces these weaker stored requests at **all**
marks. Here and below a reduct can be the term itself.

### Sufficiency

First suppose all marks have written witnesses, meaning the
unreduced uᵢ has the required sorted assignment whenever i is
marked. Take that assignment for Vᵢ there. Work also with
additional local variables whose actual declarations reduce
to the indicated θ instances, in an R-valid context. At an N
node m:X we obtain

    mθ : Xθ in R ,

with one exception. For m=λΔ.zᵢ, including the empty prefix
of lambdas, use Π(Δθ).Vᵢ in place of Π(Δθ).Aᵢ. Here Δ lists
the successive written domains.

Prove this by induction on the decorated tree. Variables use
assumptions, or reduction of their declarations. For a product
both children are assigned literal sorts, excluding the
exception. At application the operator in N is neutral with
a variable head outside Z, hence has its exact assignment.
The argument gets a convertible assignment. Join the domains
alone, keeping the codomain. This gives the exact instantiated
return, even when it has no known sorting. At a lambda outside
the exception, use the exact body assignment and the two exact
formation premises. In the exceptional case with nonempty Δ,
i has a mark. Each domain has the required R sorting and Vᵢ
has sort e. The rules (s,e,e) form the whole altered chain
from inside out. Weakening Vᵢ across the binders is legitimate.
This proves the first assertion.

For the full claim choose θ⁺ keeping all Aᵢ and replacing uᵢ
by the selected w only at indices having just stored marks.
For a written mark keep the sorted witness at uᵢ. Thus θ
reduces entrywise to θ⁺, and at θ⁺ we can use the first
assertion on every stored proof. Now work in the written
context, using θ on the local declarations. The modified
induction on written terms gives, outside the same exception,

    mθ : C in R              Xθ ↠ C ↠ Xθ⁺ .                      (60)

A neutral spine with head outside Z still gives Xθ exactly.
Indeed the application argument need only have a compatible
assignment. For variables, products and the exceptional chain
use the previous proof. A nonempty exceptional chain reached
on a written path has a written mark. At the other lambdas
the body assignment reduces to Bθ⁺ by (60). Its sorting at
the original sort is available by the first assertion on the
stored proof, using θ⁺. **All the local variables**, including
the latest x:Dθ, can take their θ⁺ declarations by assignment
reduction. Thus the introduced product Πx:Dθ.Bθ⁺ lies between
the two prescribed products. This proves (60). At the root
the sort is literal, so the result is exact. If all requests
are stored, just use the first assertion on Eθ⁺ itself.

### Necessity

We first prove the weaker stored conclusion for any R-typed
reduct, allowing any uᵢ. Induct on the decorated proof, with
the extra local declarations now arbitrary **reducts** of
their θ instances. Every application in the original normal
syntax has variable head outside Z. Under θ these heads are
unchanged. Reductions can only change the supplied terms inside
this syntax. This applies also in a stored proof considered
as a new subject.

Inversion reaches the corresponding typing of each written
child, using the actual reduced domain under a binder. At a
lambda with body zᵢ the introduction provides a typing of
a reduct w of uᵢ and a sorting of its actual assignment, under
the local binders. Remove them as explained below. The only
remaining issue is how to follow a mark into the **stored**
proof B:q for a lambda with body b:B. Inversion gives an R
typing of a reduct of bθ at some C and an R sorting of C.
One may not simply assert Bθ ↠ C in a multivalued table.

Write b=λΔ.r, peeling all initial lambdas, and B=ΠΔ.L from
the N proof.

1. If r is a spine headed by a variable outside Z, every such
   C is a reduct of Bθ. For the spine, the declaration is
   available in reduced form. The original unreduced declaration
   already has the products used at its successive arguments
   by the **exact N** rules. Variable and application inversion
   give the bound by substituting the actual reduced arguments
   into the codomain reductions, as in §53. For the leading
   lambdas use introduction inversion and compose the assignment
   reductions. Apply induction directly to the stored proof.
2. Otherwise r is a product, a sort, or one of Tᵢ,zᵢ. L is
   a literal sort or Tᵢ. No mark can be in the proof of that
   leaf. All marks in ΠΔ.L must be in its domains. Inversion
   of the leading introductions shows that C still has those
   product positions with domains reduced from the indicated
   θ instances. Invert the sorting of C through the products
   and apply induction to the corresponding domain proofs in
   the store. This argument never compares the possible
   terminal sorts.

For the exact written claim, invert the typing of Eθ itself
down the written path. The body of the marked lambda is uᵢ
unchanged. The same extraction therefore works without a
reduction in that input.

**Removing the locals.** If w:U and U:s hold in an extension
and w comes from the base, introduce λd:e.w there using
(e,s,e). Remove the suffix from this weakened lambda by
[Thin.drop](../formal/FrontierResearch/Thin.lean#L116-L131).
Invert the resulting introduction and substitute e for d in
the body and return sorting. Thus w has a sorted assignment
in the base. It was unnecessary to assume that U omitted
the locals. A reduct of the weakening of uᵢ comes from a
reduct of uᵢ since reduction lifts back through renaming.

For a variable-headed uᵢ all ordinary assignments of w are
convertible to Aᵢ by variable generation, successive product
comparison and ordinary reduction. Apply
[SortPaths.joint](../formal/FrontierResearch/SortPaths.lean#L103-L106)
to the recovered sorting and Aᵢ:e. Isolation gives e, proving
(59). In particular there is no assumption of general uniqueness
of types. For sufficiency only, a sorted assignment at e that
is compatible with the indicated type was enough even for
non-neutral inputs.

### Every stored depth occurs

Use one pair and put E₀(T,z)=τ(T,z) from (56). Given
V(y)=Eⱼ(T,y), use fresh binders to form

    Eⱼ₊₁(T,z) = Πh:(Πy:T.V(y)).Πr:(Πy:T.(e→V(y))→e).
                    r z (λd:e.h z)
    Cⱼ₊₁(T,z) = Πh:(Πy:T.V(y)).Πr:(Πy:T.V(y)→e).
                    r z (h z) .                                   (61)

These are N judgments at e. In both, h z has assignment V(z).
The declarations use only V(y), with y local. In Eⱼ₊₁ the
lambda forces a visit to V(z). In Cⱼ₊₁ no such visit occurs.
Thus the only mark in Eⱼ is at stored depth j, and Cⱼ₊₁
has none. This is true for arbitrary j by induction. In
particular there is no fixed depth cutoff in this test.

[The finite check](../experiments/overnight-identity-r2/lamstore.py)
verifies the exact normal proof and the depths 0–4. It checks
an instance with A=(λx:e.e) e and u=v e assigned I(e) e,
so neither assignment reduces to the other. It also checks
two rule outputs at the same product in the multivalued table
of `arguments.py`. These are positive examples. A targeted
Lean 4.33.1 stdin check importing `Thin` proved the single
binder removal above for an arbitrary declaration, using
only e:e and (e,s,e) for the input sort s. It returns a
possibly different assignment and sort. It reported
`propext` and `Quot.sound`. The classification is informal.

## 57. How many inputs remove the obstruction

Apply §56 to all predicates from (58). Write

    P = ΠZ.e                  F = λZ.E .

F is closed and normal. It has type P in R. Work with ordinary
typings and handled inputs as in (55). Count the arguments
one at a time, including type arguments. Let t range from 0
to 2n. Write f for F applied to a list α of length t and S
for its resulting assignment. Use the canonical suffix of P
filled with the earlier arguments, or any ordinarily sorted
convertible type.

**Theorem.** F passes every operator test on handled inputs.
At each prefix f handles S. For the additional conclusion

    L((p:S),f) in the same R-valid Γ,                              (62)

the following rule applies.

* If every marked i satisfies 2i−1 ≤ t, (62) always holds.
* If some marked i satisfies 2i−1 > t, requiring (62) universally
  is equivalent to historical EP in Ω⁺ or ★ in the respective
  sense. It suffices to require it just with α consisting of t
  copies of e, in contexts v:W as in §55.

Thus the threshold is zero for no marks, and otherwise 2i−1
at the **last** marked pair. Already the type argument in
that pair suffices. This is a conditional boundary. It does
not say that there is a failure below the threshold. Even
in the second case F is lower in C033.

### The positive implication

Use the residual form Q(α) of f. This is λ over the remaining
parameters with the earlier ones filled in E. When t is odd,
one remaining annotation is an already supplied A. Handling
is invariant under conversion. To prove it here, after any
request in Q(α) one can use a common further reduction of
each supplied term in all copies. No application in E has
a parameter as operator. For each completed pair repair u
first, then choose A′:e in R below the requested A and
the repaired assignment of u. This gives **exact** compatible
images (reducing the assignment of u to A′). Repair a last
unpaired A at e as well. Exact substitution in the generic
proof of Q gives the desired response. The answer has type
convertible to S. Successive ordinary product comparisons
give precisely these possible inputs, with no input beyond
2n. This proves the handling assertion, including after
permitted renaming. As in §55 this gives lower membership.

When t=2n, S=e and f has no lambda reduct by ordinary
generation. Use the neutral input fact of §51 for (62).
Otherwise put r=2n−t. Translate an expression m with free
p:S by replacing each literal spine p c₁ … cⱼ, 0 ≤ j ≤ r,
by

    Q(α, Rα(c₁), … , Rα(cⱼ)) .

Call the translation Rα. Treat longer spines structurally
past r. Other clauses are structural, leaving old redexes
at the root. Avoid capture of free variables of α.

Here are the details needed when E contains many binders.
Substitution of Q(α) for p reduces to Rα. Translating then
substituting for another variable reduces to translating
after that substitution, as in §55. Induct on syntax. At
a spine keep the prefix and follow all argument reductions
in the residual form. At an application newly exposing
a partial spine, contract the corresponding first lambda
in the residual form. This also proves monotonicity under
reduction, using the substitution line at an old redex.
These comparisons are raw. For ordinary m we have

    d(Rα(m)) ↠ R_{dα}(d m) .                                      (63)

At an old redex use the substitution comparison. At a spine
through r, development enters each supplied term separately.
Indeed no Tᵢ or zᵢ heads an application in the normal residual
template. At an ordinary application outside these cases the
translated operator cannot have newly become a lambda. A
partial spine would have been included in the spine case,
and an application past r is impossible by the literal
return e. Develop the children and close any newly exposed
prefix. This proves (63) by induction. No normality of α
was used.

Let Πp:S.b satisfy (44), using the canonical S. As in §55
continue a request on b[Q(α)/p] to R_{dʲα}(dʲ b). Repair α
below dʲα as in the handling proof, obtaining β with exact
R inputs. Pass to Rβ by reduction. Request the corresponding
change of S and dʲ b in the given product. Its R-sorted
response has the form

    Πp:S′.b′ .

Only in the odd case can the declaration have changed. Its
leading domain is then L below the repaired A*. We show that
Rβ translates the body proof to **exactly** its translated
assignment, in the translated later context.

Induct on the R proof. For a literal spine through r invert
its applications to p. At each type input the assignment
must be exactly e. At a value input its assignment reduces
from the corresponding type argument, or from L in the
initial odd case. By the induction hypotheses on those
inputs and monotonicity these same comparisons hold for
their translations. Each remaining pair can use the fresh
bound variables of Q. Thus all 2n parameters meet the
compatible-input premise of §56 in the body of Q.

All marked indices now meet even the written request (59).
For completed marked pairs in β this is by the chosen exact
images. For an unfilled value slot of the initial odd pair
use its new bound variable at A*. If a translated argument
has filled it instead, the recovered assignment reduces
from the weakening of L. Continue this assignment to one
with R sort e by handling of A, just as in §55. No later
index is marked. Hence §56 sorts the instantiated E at e.
Close the residual lambdas. Their domains have the required
sortings from the translated type arguments, β and the
generic binders. The resulting canonical suffix assignment
reduces to the requested translated one by the spine
inversion, including at bare p. On all other nodes use the
structural clauses, the forward substitution comparison and
monotonicity. The sort of b′ is preserved. This proves (62).

### The other implication

Fix any unstarted marked pair i. If the corresponding EP fails,
take Γ=v:W and g,M,N as in §55, so that v e:N and λd:e.v e
has no R typing. In particular **no reduct** of v e has an
R-sorted assignment, since v e is normal and (e,s,e) would
permit introduction.

Fill the first t slots by e. Let S be the resulting normal
suffix type and let Q be Q(α), now normal. In (57) replace P
by S and replace the argument of r in J_p by

    p c₁ … cᵣ

where all entries are e except for j w and z e in pair i.
This uses the generic z of (57), separate from the variables
of Z. Each generic pair meets its declaration **exactly**.
Thus the modified D_g is normal, and its product declaration
is R-sorted at e. For its body calculation specialize the
arguments j,w,z to g,i₀,v, writing i₀ for the identity of §1.
The special pair becomes M,v e. Lower the domain M to N
to accept v e. This gives the R typing D_g:S→e by the same
two uses of h as in §55.

There is a single reduction sequence from D_g Q to normal
form. First supply Q, then consume the r arguments one at
a time. All the generic inputs are normal and neutral in the
sense of having no lambda reduct. At every prefix the residual
template is normal and the only redex left, if any, is the
next application. This uses the no-operator property of (58).
Up to but **excluding** the step consuming the special value
z e, the specialized residual operator still has an R typing
by exact substitution of all inputs already consumed, using
M:e if needed. The remaining inputs can be given by the same
domain reduction as above. Thus the product itself has R sort
e at every such state.

From that step on, any R typing would force an R sorting of
a reduct of the specialized return, by the l₁ argument of
§55. That return has the form

    (λZ′.E[earlier inputs]) e … e ,

with Z′ the remaining **whole** pairs and with M,v e already
supplied. The list may be empty. Any reduct still has this
form with a shorter prefix of remaining binders and reductions
in the inserted copies of M. Indeed all further arguments
are e and neither a parameter nor the application v e can
create a redex at a template head. Invert any remaining
applications and lambdas. This gives an R typing of a reduct
of E with pair i filled by M,v e and all others by e,e or
by fresh variables at the remaining declarations. Those
declarations are normal. The necessity in §56 now gives an
R-sorted assignment of v e, impossible. Extra binders can
be removed as in §56. In particular the final normal product
has ordinary sort e by subject reduction and neither historical
ending. Test 1 of §51 contradicts (62), using conversion
between f and Q. Conversely EP implies (62) by ordinary
substitution and reduction, as in §55.

[The two-pair controls](../experiments/overnight-identity-r2/lamstore.py)
put E₂ and C₁ of (61) on opposite sides of an arrow and swap
their inputs. Only one index has a mark, at depth two. Each
control checks the five individual steps and all six R
sortings in a case where N=e. They do not test failure.

## 58. Getting the requested reduct itself

This strengthens the structural tests of §§44–45. The input
can head applications, including calls made after substitution.
For instance g=λp:H.p H p e e uses its parameter twice and
applies the result to two more arguments. All its matches
are literal, as are those of g i. The result below gives
**every** reduct of g i at e without computing its normal form.

**Theorem.** Take a decorated D derivation m:T in an R-valid
base Γ in any PTS. Suppose either comparison graph in §44
passes, or (30) in §45 is established by its structural
comparisons and graph test. Then

    for each m ↠ n there is T ↠ V with Γ ⊢R n:V .                (64)

With no omitted branches the subject is also strongly
normalizing. In particular both results hold if the input
uses only common rules. Those rules need no normality of
the syntax. Changing the type of a free variable by ordinary
context conversion in an R-valid replacement context still
permits (64). For (64) at T itself, keep the final sort premise
of the historical rule as in §44. At a literal T=e the result
already has the exact type.

**Omissions.** One may stop at a subproof which is a weakening
of a base judgment u:U, where u has no lambda reduct. Require
(64) for that base judgment and give it a plain slot as for
a sort. It need not normalize. If this position is reached only
through a stored edge, it suffices that u handles U. A change
of base context requires the omitted premises there too. Keep
the syntax for all label computations. The measured reductions
ignore steps inside these pieces.

For projection inputs (31) proved by the structural solver,
without omissions, the same conclusions hold for E(q) **and**
the corresponding g i. No assertion here upgrades an arbitrary
solution by semantic inclusions, or handling of a term merely
convertible to the input, to (64).

### Dropping the store at its call

Record the chosen codomain at a lambda as a third field C
under the same binder, as in §2. Use ordinary compatible
reductions in all fields, with the single root rule

    (λx:A.(b | C)) a  →  b[a/x] .

In particular **do not keep C[a/x]**. An omitted piece is
a single inert symbol for the reduction test. In the actual
typing we remember its current subject, its assignment and
its base witness. Call the resulting finite tree ignoring
these payloads the skeleton.

Suppose the skeleton is strongly normalizing. This alone
suffices for (64). Here are the details of the inference.
They adapt the [C017 proof](../research/claims/C017.md#following-ordinary-reductions).

* A reduction of the typed subject has a new decoration at
  the original D assignment. On the skeleton it takes zero
  or more steps. A reduction inside an omitted piece updates
  the payload by ordinary subject reduction, preserving its
  witness. Such a piece never supplies a lambda for an outer
  contraction. At a contracting call, compare products and
  convert the argument to the actual domain in D. Substitute
  its decoration in the body, skipping the discarded store.
  The old assignment is restored by ordinary conversion using
  the sorting of the application result. This sorting follows
  by ordinary product correctness and substitution. Under a
  binder whose domain changes, use ordinary context conversion
  in both fields. Weakening and ordinary conversions do not
  change the skeleton. These operations preserve the omissions
  because they are weakened from the fixed base. No piece
  reached only through a store becomes written.
* On a strongly normalizing skeleton use induction on the
  maximum reduction length followed by tree size. There are
  finitely many next steps. Every child decreases this measure.
  Prove two conclusions together. With the stated omissions
  obtain immediate recovery, meaning an R assignment below
  the given type. With just handling at **all** omitted pieces
  obtain immediate recovery of *some reduct* of the subject.
  At a given node prove the first assertion from the assertions
  on smaller measures. Then for the second, move each written
  omitted occurrence separately to a reduct with immediate
  recovery, using handling. This leaves the skeleton unchanged.
  The first assertion just proved applies to this decoration,
  taking the immediate witness only at the **current** payload.
  More precisely the first assertion in this induction needs
  immediate witnesses only at current written payloads and
  handling on stored paths. On the initial tree (64) at written
  omissions ensures this for any requested reduct.
* For the first assertion use those current witnesses at leaves.
  Strip ordinary conversions by joining assignments. Products
  recover their exact sorts, and applications join domains
  before applying the unchanged argument. At λx:A.(b | B)
  first recover the domain's sort. Under x:A recover b:V
  with B ↠ V. Follow that path on the stored proof B:q.
  The resulting skeleton is below a proper child. Use the
  **second** assertion there, getting some V ↠ W with W:q
  in R. Reduce the assignment of b to W and use the original
  product rule. This proves the simultaneous induction and
  hence (64).

Here ordinary conversion of the base declarations affects
only variable generation and validity, neither of which
requires a new skeleton. At a variable start with the actual
R declaration in the new base and join with the ordinary
assignment. With no omissions each written one-step reduction
takes at least one skeleton step, giving the normalization
claim as well.

### Why the graphs certify this stronger fact

Use the usual reducibility candidate argument. For the method
see [Donnelly and Xi, 2007, §5, pp. 120–122](https://www.sciencedirect.com/science/article/pii/S1571066107002356/pdf#page=12)
on Curry-style System F. The reduction with the third field
and the following use of the two graphs are specified here.

A candidate consists of strongly normalizing skeletons, is
closed under one step, and contains any non-lambda whose
immediate reducts all belong to it. Thus every variable and
inert symbol belongs. These sets form a complete lattice.
Use intersections and the top set of all strongly normalizing
skeletons. For a join take the intersection of upper bounds,
since a raw union need not be closed under the last clause.

Let K ⇒ L consist of t such that t a belongs to L for all
a in K. This is a candidate, with the variances in §44.
Apply to a variable to infer normalization. Closure is by
reduction in operator position. For a non-lambda t with
all its successors in the arrow, prove t a belongs to L
by induction on the reduction length of a in K. The
operator steps use the assumption, the argument steps use
induction, and there is no root step.

To put a lambda into the arrow, it suffices that A, b, C
normalize and b[a/x] belongs to L for every a in K. For a
fixed a apply the non-lambda clause to the whole call.
Induct on the sum of the four lengths. At the root use
b[a/x]. If a field or argument steps, the new contractum
is a reduct of that term, by substitution or by reducing
all changed copies. This induction needs no assertion that
C[a/x] normalizes. It therefore respects the **separate**
slot of x in the store in §44.

Use these candidates in the equations of §§44–45. The two
signed fixed point constructions use only completeness,
arrow variance and, in §45, meets. Thus the same successful
structural graphs, with the same signs, solve the new
inequalities. In §45 compute labels on the original syntax
and use an arbitrary candidate with each variable label
as before. The substitution identity for the interpretation
of an assignment holds by the same raw calculation. The
actual skeleton substituted for that variable need only
belong to the candidate of its declaration.

Induct on the decorated proof with such skeletons for the
free variables. Variables, applications and conversions use
the inequalities exactly as before. A product belongs to
every candidate since its children normalize, using a fresh
variable for the second. Prove this by induction on their
lengths. At a lambda the three fields normalize by induction
with fresh variables. For an argument in the domain candidate,
use it in the body induction. In §45 one gets every factor
of the return meet since the label and candidate for reading
the bound variable in an expression are arbitrary. Use the
arrow introduction just proved. At omitted branches use the
inert symbol. Taking variables for the initial substitution
proves normalization of the skeleton. Common rules alone
need no comparisons (30), so already one label suffices.

For (31) decorate qⱼ=λk:Cⱼ.k q₍<ⱼ₎ using the actual codomain
Xⱼ(q₍<ⱼ₎). Its stored sorting exists in D by substitution,
using ordinary conversions on the earlier q. It need not be
the sorting used in the R introduction. The generic N proofs
of Cⱼ and Xⱼ give normalizing fields after the earlier supplies
by the same candidate induction. With k a variable, k applied
to the earlier inputs normalizes. With any k in [Cⱼ], the
chosen prefix pairs give the result candidate [Xⱼ], included
in [Yⱼ] by (31). Thus the decorated projection belongs to
the candidate of its prescribed declaration. This proves
the induction on the list. Apply it to E. For g i use the
same argument at r=λk:K.k q with result e, then use the
literal rules on the remaining term in §1. This proves
both projection assertions.

### A direct check by type erasure

A second sufficient certificate is a Curry-style System F
typing of the following untyped term, with fresh δ, Iₐ
(the inert symbols) and K=λu.λv.u. Preserve variables and
applications. Use δ for sorts, Iₐ for inert symbols and

    |Πx:A.B|           = K (K δ |A|) (λx.|B|)
    |λx:A.(b | C)|     = K (K (λx.|b|) (λx.|C|)) |A| .            (65)

This commutes with substitution. A root step uses the two
discards and then beta. Each field occurs as a subterm, so
any skeleton step gives a nonempty beta path. Strong
normalization in System F implies the required one here.

For clarity the common rules always give such a typing.
In **types** read a term variable x as a type variable X
and a product as ∀X.(⟦A⟧→⟦B⟧). Read all other constructors
as O=∀W.W. Give δ type O in an open System F context and
x type ⟦A⟧ at a declaration x:A. These type readings
commute with substitution by structural induction, since
an application stays an application under substitution.
At application instantiate the quantifier by the reading
of the written argument, then apply. At lambda generalize
over the fresh X. The discarded terms in (65) are typed by
their own premises. Products give O since K returns its first
argument. This proves the translation on the common rules,
including all stored sortings, without translating any rule
of arbitrary PTS conversion.

### Checks at the hidden product

Return to §46. **Every reduct of each of the two hidden
products there has R sort e**, including paths that retain
the outer call. For the first products use the two-label
comparison in that section. Omit S only as a subject, with
(64) from §4. No reduct of S can be a lambda by that very
result. This proves the assertion after the initial head
step. If the outer redex survives, its domain can only be
E₀ or L₀. Work under p at that actual domain. The same
comparison works in the product body. Use p:L₀ as a base
leaf, since its declaration reduces to L₀. In particular
the application L still has label 0. Invert no unproved
sortings of reducts of S. The theorem gives R sort e at
the requested product body. Close the lambda and lower
its domain to L₀ to accept r. These cases exhaust the paths
since r is normal. The two-label projection comparisons of
§46 also now give (64) for their g i.

[The check](../experiments/overnight-identity-r2/discard.py)
reuses the two-label comparison with the actual tower,
and checks six distinct expressions at or just after the
outer call with the tower represented by a variable. For
the g i at the start of this section it checks the exact
common-rule derivation and all six reducts including the
input. The two graphs of §44 have odd walks of length two
there. The common-rule argument needs neither graph.

A raw control explains the choice of root step. Put
d=λx:e.(x x | e) and apply λx:e.(e | x x) to d.
The separate slots pass §44. The skeleton contracts to e.
Keeping the store after substitution would permit reduction
of d d indefinitely in the discarded branch. These raw
self-applications are **not** claimed typed in the PTS.
The theorem concerns the new immediate discard rule. It
does not infer strong normalization of all the
[C017 marked terms](../formal/FrontierResearch/Marks.lean#L7-L24)
with their original two steps.

For the hidden product of §7, a graph on a convertible
representative still need only provide handling to find a
sorted join. The new conclusion (64) instead recovers the
specific V when the successful graph is on the old B:q
itself, with the stated base conditions. This cannot justify
a comparison through a still unproved occurrence of the same
sorting.

## 59. Allowing arbitrary R proofs in the forward test

The sufficient half of (59) needs **no normality**, even of
the assignments. The proof can use any number of assignment
reductions. The following converse in §60 uses proposals for
all R proofs of future terms, since changing the proof or the
subject can change the marks.

Allow a fixed R-valid base Δ before Z in (58), and extend
Δ to any R-valid Γ for the actuals. Take Δ,Z ⊢R E:e,
retaining θ and (59). Extract the same marks on an R proof.
At an assignment reduction visit its premise. At a lambda
use the domain and codomain formation subproofs of its
introduction, before reducing its assignment. Here and below
one can use a tree with lookup and axioms directly in the
current context. Push weakening to the leaves. A product
sorting at a literal sort in such a tree gives its two
formation premises with their actual sorts, since a sort
cannot reduce. Conversely, rebuild R from such a tree in
an R-valid context, first using the domain premise to extend
the context. Thus no sort or validity premise is omitted.

**Theorem.** If (59) holds on this tree then Γ ⊢R Eθ:e.
In particular if no marks occur, each uᵢ needs only an R
assignment convertible to Aᵢ, with Aᵢ:e as before. There
is no requirement that an assignment of uᵢ can be sorted.
This also holds with a literal conclusion sort other than e.

### The path fixes the end of an assignment

Use the path of §8. Go to the body at a lambda, to the
operator at an application, and otherwise stop. If it ends
at a free zᵢ, **every** R assignment has the shape

    ΠY.Tᵢ                                                        (66)

with Y a possibly empty telescope. The terminal variable is
weakened under Y. Invert along the path. The initial lookup
has exactly Tᵢ. Introduction prepends a product, application
removes a product and substitutes into the rest, and assignment
reduction keeps the spine of products down to the variable.
This works for an arbitrary PTS. A targeted Lean 4.33.1
stdin check proved (66) from the path, a lookup at a variable
and an R typing, using `Pair.varInv`, `Pair.appInv` and
`Repair.generation`. The checked theorem `terminal59` reported
`propext` and `Quot.sound`. The following transport argument
is informal.

As a consequence, a node assigned a literal sort never has
such a path. A lambda with such a path has a **written** mark
somewhere on the path. Indeed the last edge into zᵢ must
be from a lambda. A bare zᵢ cannot be an operator.

### Two supplies in one proof

As in §56, let θ⁺ reduce only the inputs with stored marks
but no written ones to their selected witnesses. In
particular θ ↠ θ⁺ entrywise and all type entries stay Aᵢ.
Write Vᵢ for the chosen assignment of the original uᵢ,
using its sorted witness at a written mark.

First use only θ⁺, for which every marked input has a sorted
witness. Next use θ on written subjects with θ⁺ on the type
side. The common induction statement for this second pass is

    mθ : Xθ⁺                                     off the paths (66)
    mθ : Π(Yθ⁺).Vᵢ                               on a path (66).     (67)

Here m:X is the node of the given tree. Use R throughout.
Local declarations after Z in the target must reduce to
their θ⁺ instances. In the first pass replace θ by θ⁺ and
use the assignments chosen there instead. We give the
induction for both passes. In the first, do the full tree.
In the second, use the first pass for the stored subtrees.

1. Lookups use the supplied assignments or reduce to the
   indicated declaration. Products recover each chosen sort
   and extend at the written domain. It reduces to its θ⁺
   instance. An assignment reduction on a path (66) can be
   performed with Vᵢ replacing the terminal variable, since
   only the domains in Y can change. Elsewhere substitute θ⁺
   into the reduction.
2. At application the supplied operator has its θ⁺ domain
   in **both** cases. Join this domain alone with the
   assigned type of the written argument, convertible by
   (67). The codomain received the θ instance of the
   argument. Reduce those copies to the θ⁺ instance.
   An altered terminal Vᵢ does not use that bound variable.
   This gives exactly the requested conclusion of (67).
3. At λx:D.b with introduction codomain B, sort Dθ at the
   indicated sort. In the extension x:Dθ the stored proof
   gives Bθ⁺ at its indicated sort, using the first pass.
   If the path ends at zᵢ, B=ΠY.Tᵢ. The first pass on the
   **original formation proofs** of these products supplies
   every domain at its original sort. Their last codomain
   Tᵢ had sort e by lookup. Use Vᵢ:e instead. This is
   available because of the written mark on that path.
   Re-form with the original rules. Thus in either case
   we have exactly the sorting needed for the assignment
   obtained on b. Introduce, then lower just Dθ to Dθ⁺.

This proves (67). At the starting sort it gives the theorem.
In particular this is not an appeal to uniqueness of sorts
of Aᵢ. The proof uses the specific *old* formation choices
at (66). The crucial variable tail was fixed **before**
putting in the Aᵢ, which can themselves expose products.

## 60. A universal test using fresh variable heads

We can now remove normality of **all** the predicate data
in §57. This also makes precise the difference between
failing a sufficient test on one proof and having no suitable
proof on any future term.

Use Ω⁺ for universal historical EP, or separately ★ for EP
in ★. Take an R-valid Δ, Z as in (58), and just

    Δ,Z ⊢D E:e        P = ΠZ.e        F = λZ.E .

For 0 ≤ t ≤ 2n call pair i unstarted when 2i−1 > t.
A proof is clear at t if the inspection of §59 finds no
mark on an unstarted pair. Marks in a store count too.
Consider

    For every E ↠ E′, some E′ ↠ E″ has a clear R proof
    at e in Δ,Z.                                                   (68)

**Theorem.** The following are equivalent for this E,t.

1. In every R-valid extension Γ of Δ, for every handled
   ordinary prefix α of length t, (62) holds.
2. Historical EP holds in the indicated sense **or** (68)
   holds.

Thus if EP fails, the precise question on the generic side
is (68). The proof gives **one test context and one normal
function for all E** at fixed Δ,n,t in that case. The function
applies its argument inside a product, and uses it just once.
No witness of failure is known. The second alternative is
useful unconditionally for a positive answer.

### From clear proofs to substitution

EP implies 1 directly by ordinary substitution and reduction.
Suppose (68). Use Q(α), S and (63) of §57, now showing the
dependence of Q and Rα on E when needed. All new arguments
are ordinary at the required type up to conversion. Under
the generic declarations **no Tᵢ or zᵢ can head an application
in E or a reduct of E**. Such a use would convert e or the
variable Tᵢ to a product. Ordinary subject reduction keeps
this exclusion. This is what the forward argument of §57
needed from normality.

In detail, reduction of E reduces Q and the translation in
all copies. In (63) also change E on the right to d E.
At a spine, one development of E filled with actuals is
d E filled with their developments. This follows by induction
since no replaced variable is applied, even in an annotation.
The same calculation holds at each iterate. The forward
substitution comparison for the translation does not require
development of E. Its local rule only consumes the remaining
initial lambdas. At an application past the entire list the
ordinary sort e still excludes that case.

Consequently for any product test at the canonical S, after
joining and developing we can use dʲ E, dʲα and dʲ b, with
one common j. By (68) continue dʲ E to E* with a clear
R proof. Repair dʲα as in §57. Use the translated body proof
there with E* in the residual operators. At each literal
spine use §59 on the clear proof in place of §56. The
completed pairs have exact witnesses. For an unpaired
type argument A an arbitrary translated value has an
assignment below a weakening of A and this can be sorted
further at e by handling. If that value is still bound,
its declaration at the repaired type suffices. The remaining
indices have no marks. All the needed assignments are
therefore obtained without reducing the translated arguments.
At t=2n there is no operator to translate. Develop E[α]
to the same joint instance and use exact substitution in
E*, obtaining handling at e. Use the neutral input fact
as before. This proves 1.

### A conditional source of independent tags

Assume now that EP fails. Fix **once** the closed g,G,M,N
and the data giving W in §55. To avoid clashes let ι denote
the polymorphic identity, so M=g ι ↠ N. Recall that N=c[a/h]
has no R-typed reduct, h:D ⊢R c:e, and a has the type D₀
below D. Write I for the set of unstarted indices.

Extend Δ by the actual variables Tᵢ:e,zᵢ:Tᵢ of every started
pair, including the value variable of a pair whose type alone
was supplied. For each i in I add distinct fresh variables

    kᵢ:e→e      vᵢ:Wᵢ       Wᵢ = (λh:D.e→kᵢ c) a .

Call this Γ. The declarations have R sort e. Put

    Aᵢ = kᵢ M            uᵢ = vᵢ e .

We have Aᵢ:e and uᵢ:kᵢ N in R, with Aᵢ ↠ kᵢ N.
Indeed Wᵢ first exposes e→kᵢ N. Every R assignment of
uᵢ reduces from kᵢ N by first-product factorization.
No reduct of kᵢ N has any R typing. Inversion would give
a typing of a reduct of N, and [Thin.drop](../formal/FrontierResearch/Thin.lean#L118-L131)
would remove the extension, including Δ. Thus under **any**
additional valid binders there can be no typed lambda with
immediate body uᵢ. This uses all possible assignment reductions
and sorting rules.

Here is a reflection argument related to the earlier
[neutral reflection theorem](2026-12-14-neutral-reflection.md#why-the-substitution-reflects-typing).
Its normal-image premise would be wrong for kᵢ M. Instead,
in a generic expression replace each unstarted Tᵢ independently
at each occurrence by kᵢ L with M ↠ L. Replace zᵢ by vᵢ e.
Leave started pairs and later local variables fixed. Call
the result a representative. The L are closed.

* A representative has a **unique** generic expression.
  Neither kᵢ nor vᵢ by itself is an image. Thus one can read
  the tagged applications as single variables and all other
  constructors structurally. In particular an actual product
  or sort reflects that constructor.
* Every reduction of a representative gives a representative
  of a generic reduct. A step inside kᵢ L just changes L.
  Neither code can become a lambda. A contracting application
  across other nodes projects to the generic contraction since
  representatives are preserved by substitution for local
  variables. Different copies can reduce independently.

**Reading a typing backwards.** In Γ with later local
declarations representing their generic versions, every
R typing of a representative yields a clear R proof of its
generic expression. The actual assignment represents the
generic one. Assume generic validity, initially that of Δ,Z.
Use the local trees of §59. In this induction one may first
produce a local tree without checking ambient validity, then
rebuild R at the valid root. The actual nodes all have valid
contexts by their formation premises.

For kᵢ L the only possible assignment is e, by the declared
function type. Use Tᵢ:e. For vᵢ e the assignment has form
kᵢ L with N ↠ L. Use zᵢ:Tᵢ. Elsewhere induct on the given
tree. Variables use the corresponding declarations. At an
application, inversion of the two projected assignments
gives exactly matching domains by uniqueness of decoding.
Substitution for the product binder gives the projected
return. Reduction of an assignment projects by the preceding
raw calculation. For products and lambdas use the same
formation choices. At a lambda the stored codomain projects
to the very type obtained from the body, again by uniqueness.
No new forbidden mark can occur at its root since that would
be a typed lambda with immediate body vᵢ e. This proves
reflection, including in the inferred fields.

It follows, writing θ for the indicated supply with L=M,
that

    Δ,Z has a clear R proof of E:e    iff    Γ ⊢R Eθ:e .            (69)

For the forward direction use §59 with the started variables
as their own images. Also, **some** reduct of Eθ has an R
sort iff some reduct of E has a clear R proof at e. For
necessity project the reduct, then the proof. The generic
sort must be e by the ordinary typing, subject reduction
and isolation of e. For sufficiency specialize the generic
reduction first, then apply (69). Importantly, the last
existence equivalence is not a cofinality assertion about
Eθ. One could request kᵢ N in a written copy and lose the
typing of that copy permanently.

### Testing all generic requests while keeping M out of the subject

Take for α just the started variables in order through
position t. They handle their types. Let S be the remaining
suffix of P. Work in Γ. Use l₁,l₂ from (57). With j:G and
w:H put

    Zᵢ(j,w) = e→kᵢ (j w)                for i in I .

Use fresh yᵢ:Zᵢ(j,w) in increasing order. Let R(p,j,w,y)
apply p:S to the remaining slots. If t is odd begin with
the missing value variable z of the started pair. Then
use kᵢ (j w), yᵢ e for each i in I. An empty list gives
p itself. Write v and y for the respective lists.

    J_p = Πj:G.Πw:H.Πy.Πr:(e→e). r (R(p,j,w,y))
    m   = λd:e.h g ι v l₁ e          b = h g ι v l₂ m
    D   = λp:S.Πh:J_p.b             : S→e .                         (70)

Here D names the tester, distinct from the older domain
inside the Wᵢ. This term is normal. As in (57) the generic
arguments are exact. For the calls on h, lower each e→kᵢ M
to e→kᵢ N to accept vᵢ. The specialized R(p,g,ι,v) has
R sort e since p takes vᵢ e after lowering kᵢ M to kᵢ N
in its domain. Thus m and b have the required R proofs.
All these calculations are independent of E.

By 1 and §51 the call D f handles e. For any E ↠ E′
request a reduct of this call by supplying f and consuming
the residual arguments, then reducing the body template to
E′. Thus R(p,j,w,y) in the declaration has been replaced by

    E′ with the unstarted pairs filled by kᵢ (j w), yᵢ e .

All earlier variables stay as they are. Call this product
request B(E′). The declaration prefix and b are normal.
Any further reduction changes only the inserted expression.
In an R-sorted response, inversion through b and m forces
a sorted reduct of **E′θ**. More explicitly, follow the
assignment of h through g,ι,v by variable-spine inversion.
Every domain adjustment only reduces the remaining
specialized return. The resulting actual expression in the
return reduces from E′θ by substitution into the generic
reductions. After l₁, first-product factorization gives
e→E′θ as the bound, and application to e forces the return
below E′θ. Invert the introduction of m and drop h,d by
strengthening. By the existence form of (69) this yields
the clear proof required in (68).

Conversely a clear proof at any E″ below E′ permits the
product response B(E″). In its declaration supply the generic
arguments exactly. In its specialized return use (69).
This also follows from 2 ⇒ 1. Thus a single normal tester
in a fixed conditional context detects all the relevant
generic requests, including implicit ones. At t=2n the
lists are empty and (69) just recovers the original proof.
A losing product request would have ordinary sort e by
subject reduction. Both historical endings still require
the exact R sort e there. This proves the theorem.

### Two one-step controls

Over one pair define

    E⁺ = τ(T,(λx:T.x) z)       E⁻ = (λl:e.e) τ(T,z) .

E⁺ has a clear R proof at t=0. Its only step gives τ(T,z),
which cannot have any clear proof because the lambda body
is literally z. Thus the universal test for E⁺ is exactly
as hard as EP. By contrast, E⁻ has a written mark but
reduces to e, so (68) holds by confluence. The distinction
is between an available typing **now** and a response after
every generic request.

[The control](../experiments/overnight-identity-r2/tags.py)
uses N=I(e) e with a sorted future. It checks both proof
patterns and all 20, 5 and 4 reducts respectively of the
tagged E⁺, E⁻ and τ. Decoding gives exactly the generic
reducts. It also checks both product states at each of
the two steps. All endpoints succeed. The backward proof
of absence of forbidden marks needs the hypothetical loss,
which this control does not have.

## 61. Which indexed identities can erase the hidden loss?

A type family can remember its input without exposing a
product. This matters to §7 even when a supplied identity
returns its argument and **stops**. No use of that result as
an operator is needed.

As before take Ω⁺ or separately ★. In an R-valid Δ assume

    Δ,X:e ⊢D A(X):e           ΠX:e.A(X) is cofinally sorted.
    P_A = ΠX:e.A(X)→A(X)      i_A = λX:e.λz:A(X).z .

The notation A(t) denotes substitution. Neither A nor t need
have a normal form. Say the index persists if X occurs free in
**every** reduct of A(X). Consider

    L((p:P_A),i_A) in every R-valid extension Γ of Δ.              (71)

Recall (44). The assertion concerns all ordinarily sorted
bodies under p and all requests on their substituted instances.
The required property of a hidden product Πp:P_A.b is cofinal
R sorting. Ordinary subject reduction and isolation of e
give an R:e response on A after any generic request. Thus
P_A is cofinally sorted by joining the two copies, and i_A
handles P_A by the same calculation. By (53), (71) tests
application of **every handled function** to i_A.

**Theorem.**

1. If the index persists, (71) is equivalent to historical EP
   in the indicated sense. A single hidden product in an
   extension by one variable suffices if EP fails.
2. If A(X) reduces to B without X, in each Γ the test in (71)
   is equivalent to L((y:B→B),I(B)), where I(B)=λz:B.z.
   This test always succeeds if B has no product reduct.

In particular, for A(X) with no product reduct the answer to
(71) is exactly **EP or an X-free reduct**. For a product
B in part 2 the new test may still be hard, as at B=H by
§54. No decision procedure for persistence is asserted.

### A single specialized assignment

Suppose EP fails. Use the closed g:G, ι:H, M=g ι ↠ N and
h:D ⊢R c:e, a:D₀, D ↠ D₀, N=c[a/h] of §55. Choose a
generic reduct A₀(X) with R sort e. Extend Δ by

    v:V           V = (λh:D.e→A₀(c)) a .

Here and below all binders are fresh. Exact substitution
of c for X gives the R sorting inside V. Lower just D to D₀
to accept a. Thus V has R sort e. Its first product on the
weak-head path is e→A₀(N). Every R assignment of v e is
below A₀(N), by variable inversion and [C068](../research/claims/C068.md#which-product-is-relevant).

**No reduct of A₀(N) has an R typing**, even under further
valid binders. Indeed N has ordinary type e, so no reduct
of N can be a lambda by ordinary subject reduction, generation
and confluence. In each reduct of A₀(N) we therefore have
a reduct of A₀(X) with each occurrence of X filled by some
reduct of N. Check a step inside a copy or project the step
to the generic term. A projected contraction can erase or
duplicate copies but cannot capture them. Persistence leaves
at least one copy. An R typing of the whole would type that
copy by subterm inversion. Since N is closed, so are its
reducts. Remove the surrounding declarations by the
strengthening for existence of a typing used in §13. This
contradicts the choice of N. In particular λd:e.v e cannot
have any R typing. This argument needs no fresh tag like
those of §60.

Use τ of (56), and l₁,l₂,m,b of (57) with ι for i. Write
t=j w, u=z e. Put

    J_p = Πj:G.Πw:H.Πz:(e→A(t)).Πr:(e→e). r τ(A(t),p t u)
    D_g = λp:P_A.Πh:J_p.b               : P_A→e
    m = λd:e.h g ι v l₁ e               b = h g ι v l₂ m .         (72)

Here the term p t u is never applied. In particular the test
at A(X)=X uses the very ι of #137 with two inputs, both
variable-headed in the declaration, and no third input.

To see that D_g handles the indicated type, first reduce all
copies of A to A₀. This is allowed since handling is invariant
under conversion of the subject. Given any further request,
only these copies can change. For occurrences A₀(t), the
argument j w is normal and cannot become a lambda, so the
changes project to reductions of A₀(X). Join the finitely many
generic changes and continue to a common R:e response A₁(X).
Write P₁ for the corresponding product. The generic declaration
has R sort e by exact substitution and application, since
z e has precisely type A₁(j w). In the **specialized**
return we need an R sorting of

    τ(A₁(M),p M (v e))                 under p:P₁ .

Indeed M has R sort e, hence so does A₁(M). Lower just the
domain of p M to A₁(N), and lower the assignment A₀(N)
of v e to A₁(N). The application still returns A₁(M)
exactly. Consequently the displayed τ has R sort e.
Likewise h g ι accepts v by joining at e→A₁(N). Its calls
using l₁ and l₂ now give m and b with the typings in §55,
using this τ as the specialized return. Thus D_g has a
response at P₁→e. The same calculation works before the
last contraction of the identity, with i_A or its first
partial application in place of p or p t, after aligning
the annotations. In particular (72) is an ordinary typing,
also before any reductions, by direct ordinary formation
and application with conversion.

Request a reduct of D_g i_A by performing the three displayed
substitutions. Only τ(A(t),u) remains at the argument of r.
Any further change is inside the two written A(t). If there
is any R typing, follow the variable h through b and m as
in §55. Every assignment to the body of m reduces from

    τ(A(M), v e) .

The changes in the return copy of A(t) specialize to
reductions of A(M). Changes in the earlier copy only affect
the domain for v. The first product through l₁ is again
e→τ(A(M),v e), with the return copy possibly already reduced.
Inversion at m thus sorts a reduct of this τ. Its lambda
λd:e.v e is normal and remains present in every reduct.
Inversion contradicts the previous paragraph on v. The
requested product has ordinary sort e by subject reduction,
so both historical endings require R sort e. This contradicts
(71) by (53). The hidden product itself can be taken to be
Πp:P_A.Πh:J_p.b, cofinally sorted by the same alignment.
The converse follows from EP by ordinary substitution and
subject reduction as in §55.

### Discarding an index

If A(X) ↠ B without X, cofinal sorting of B at e already
holds in Γ. Weaken the hypothesis, request the reduct B
and any of its reducts, then remove X by substitution of e.
Put T=B→B. We may replace P_A by e→T and i_A by
λX:e.I(B), by conversion in (44). Necessity of the test
at I(B) follows by (55) with the handled input e.

For the converse let Πp:(e→T).b meet the cofinal premise.
We show cofinal sorting of

    Πy:T.b[(λX:e.y)/p] .

After a request on T and the body, choose an R-sorted T′
below the requested domain. In Γ,y:T′ weaken the original
premise on p. The normal term λX:e.y has type e→T′ in R
and satisfies Ready in [C087](../research/claims/C087.md).
Hence the new body has a sorted response, even after the
specified request. Form the product using the mixed rules
(T′ can be chosen of sort e). Apply (44) at I(B). This proves
the converse. The same argument works for any f:T in place
of I(B) when T has cofinal R sort e.

### An identity at a type with no product reduct

Here are details for the last assertion, since §47 took
n ≥ 1. Let B have cofinal R sort e and no product reduct.
Use (44) under y:B→B. Translate a term by replacing bare y
by I(C) for a chosen reduct C of B and each literal y u
by the translation of u. Elsewhere act structurally. This
is the empty input list in (36). The three forward reductions
there still hold. A newly exposed y u may take one extra
contraction. For (37) develop C along with the other syntax.
The only possible new lambda in operator position outside a
literal y u would come from (y u) v. This pattern is impossible
in the ordinary body or any reduct by ordinary generation,
since every assignment of y u is convertible to B. Thus
the request calculation of §47 takes any requested instance
further to the translation of a generic reduct, using a
corresponding reduct of B.

Continue the latter reduct to C with R sort e. Request C→C
and that generic reduct in the original product. Its sorted
response uses a declaration y:C₁→C₂ with C ↠ C₁,C₂. Use
(36) to follow the further generic reduction. Now translate
the R proof of the response, with I(C) for y. At bare y
lower the assignment C→C to C₁→C₂. At y u the translated
argument has an assignment convertible to B. Join this
assignment to B, then continue the join to an R-sorted Y
by cofinality of B. The join is a reduct of the weakened B
and thus uses no younger variables. Lower the assignment
to Y. This is exactly the endpoint permitted by
[C031](../research/claims/C031.md#2-keeping-the-new-declaration-available)
for the expected C₂. In particular it cannot expose a product.
The rest of the induction is the no-product proof of §47
with this one clause changed. Variables use the translated declarations,
applications join domains and project the function endpoint,
and introductions recover the required sort of the body
assignment before moving its endpoint outside the binder.
The conclusion at a literal sort is exact. This proves (44).

### Checks

[The controls](../experiments/overnight-identity-r2/closedhead.py)
use the normal g of §55 with N=I(e) e, and V=(λs:e.e→A(s)) N. They check the inferred specialized assignments
in (72) and R sort e on all four states for A(X)=X, all
four for A(X)=c X with a fresh c:e→e, and all 52 for
A(X)=(λu:e.e) X. In each case v e cannot obtain the exact
initial A(M) by reducing its assignment. These N **do** have
sorted futures, so even the last product succeeds.

## 62. A fixed closed family with no usable product

For A(X)=c X the parameter c:e→e is external. We can
also take A(X)=K X for a **closed** K. This gives an
instance of §61 in which every handled supply works for
every nonempty prefix, even as a later input. The question
at the empty prefix still has exactly the strength of EP.

### The closed operator

Use the construction and notation of [C018](../research/claims/C018.md#a-loop-with-a-visible-identity),
with its credit to the looping construction there. Change
the result of Δ from e to Q=e→e and omit the step F.

    δ    = λx:U.E x → Q
    h₀   = λx:U.λy:σ x δ.λc:E x.c δ y (S c)
    c₀   = λp:P U.λh:J p.h Ω h⁺
    cᵢ₊₁ = S cᵢ               hᵢ₊₁ = hᵢ⁺
    Kᵢ   = cᵢ δ hᵢ (S cᵢ)     K = K₀ .

Here Ω denotes the term of C018. The definitions of P, σ,
J, E, S and the superscript + are unchanged. In particular
P U is the type of predicates on U. The same domain joins
give c₀:J₀ where J₀=Πp:P U.J p → p Ω, and c δ y
in h₀ has assignment δ (d x) reducing to E (d x)→Q.
The argument S c fits as before. The body now returns Q
directly, so h₀ still fits J δ. Finally c₀ δ h₀ has
assignment δ Ω reducing to E Ω→Q and S c₀ fits E Ω.
Thus K:Q in R. The graph of §2 on the ordinary proof
in [the script](../experiments/overnight-identity-r2/closedhead.py)
has 8,801 nodes, 394 stores, no exemptions and rank two.
Hence **every reduct of K** has R type Q, since Q is normal.
The computation uses only e:e and (e,e,e) and lifts unchanged
to Ω⁺.

There is no lambda reduct of K. With ⇀ denoting one
weak-head step, induction on i gives, for all inputs,

    cᵢ p h    ⇀ⁱ⁺² h Ω h⁺
    hᵢ x y c  ⇀ⁱ⁺³ c δ y (S c) .

At zero contract the displayed binders. At the next stage
the first step of S supplies p⁺ and that of the other
operator supplies d x. The previous results ignore these
two inputs. Lifting the first path past S cᵢ and using
the second gives exactly 2i+5 steps from Kᵢ to Kᵢ₊₁.
The paths therefore concatenate to an infinite deterministic
weak-head evaluation.

For clarity, if a term has a lambda reduct this evaluation
must reach a lambda. Use the proof of
[WeakHead.standard](../formal/FrontierResearch/WeakHead.lean#L28-L104).
The simulation is unchanged. A term reducing to a lambda
simulates that lambda by reflexivity and closure under
parallel reduction on the right. Induct on this finite
simulation. Only the lambda constructor (already at a
lambda) and the prefix head step are possible. This proves
the stated variant without a normalization hypothesis.
Consequently **every** reduct of K t is K′ t′ with K ↠ K′
and t ↠ t′. No such reduct is a product, sort or lambda.
Nor can K have a normal form. Any such form would be a
closed ordinary term of product type. It must be a lambda
by generation, since sorts and products only have sort
assignments up to conversion, and a normal application
would need a free head variable. Hence K t cannot have a
normal form either.

### Every nonempty prefix succeeds

Put

    P* = ΠX:e.K X → K X       i* = λX:e.λz:K X.z .

Work in any R-valid Γ. K X has cofinal R sort e, even
after filling X with any handled t:e, by §51 since t
cannot have a lambda reduct. The generic index persists.
Thus the universal L test at i* is equivalent to historical
EP by §61. Nevertheless the following hold unconditionally.

* All ordinary argument lists have length at most two, and
  **all their arguments are neutral**. Product comparison
  gives domains convertible to e and K t. Neither can expose
  a product, so generation and ordinary subject reduction
  exclude every lambda reduct of an argument.
* Every handled term at P* handles every handled argument
  list by §51. This includes i*. For any nonempty such
  list α, i* α also passes L at its final type. After
  one input it reduces to I(K t), covered by §61. After
  two the result is neutral and handles its type. Apply
  §51 on a neutral input, or (53), to get L. These facts
  are invariant under changing the assigned types by
  conversion in the ordinary tests.
* For legal triples with type convertible to P*, membership
  in the lower class of [C033](../research/claims/C033.md#2-two-classes-of-arguments),
  membership in the upper class and handling all coincide.
  Upper implies handling by the empty test in Γ. For the
  converse, handling transports along any allowed renaming.
  A reduction of the renamed term lifts to the same
  contraction before renaming, even if two variables have
  the same image. Rename the R response and assignment
  reduction. All upper arguments handle their types, so
  the previous calculation gives the lower test at every
  such renaming and every convertible ending type.
* Even at P*→e the two C033 classes coincide. The only
  possible argument has type convertible to P*, where
  they coincide in every target context. Thus the defining
  tests against the two classes are identical. If EP
  fails, the handled D_g in (72) for this K belongs to
  **neither** class, since it already fails against the
  lower i*. Neither endpoint of this particular failure
  can be incident to a C033 arrow. This does not exclude
  the odd walk forced elsewhere by C033.

The issue in §7 therefore survives even when ultimate
function output, non-neutral inputs and differences between
the two argument classes at these types are all excluded.
In (72) the missing sort is needed for m under h. The
extension v:V is R-valid but V is **not** cofinally sorted
in this conditional construction. One cannot close over v
and retain handling by simple abstraction.

### Checks and scope

The script checks the first three paths of lengths 5, 7
and 9, and the finite graph on the initial proof. The
unbounded path assertion uses the induction above. For a
separate check I asked on stdin whether K itself has the
exact R type Q. In Lean 4.33.1 using
[the earlier imports](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3),
`Certify.sound` at fuel 28 with the three displayed
changes succeeded by definitional equality on the check,
with `propext` and `Quot.sound`. This tests the initial
typing in ★ only. The path proof, graph argument,
comparison of classes and conditional equivalences are
informal. No loss of a typing has been exhibited.

## 63. What joint recovery implies after a substitution

In §62 one declaration is not jointly recoverable. The
question is what a failure can look like if we exclude
that source. This section and the next relate the open
question in §24 to the hidden product of §7. They give
a consequence for arbitrary finite compositions, including
the use of an intermediate result without a recovery proof. The assumption
below is **open**. This is not an unconditional recovery
argument.

Use any table with e:e and the two mixed rule schemes. All context
reductions in these two sections are pointwise in the
declarations. Call an ordinarily valid Γ recoverable if after any
request on it there is a further R-valid Γ′. Write
joint for the following property of an ordinary m:T there.

    For every request on Γ and m there is a further R-valid Γ′
    and a further m′ with some Γ′ ⊢R m′:U, U ≡ T.                  (73)

This includes recoverability of Γ. An extra telescope over Γ
can be part of the context. In the empty context (73) is
handling, with the ordinary typing understood. All assertions
about (73) are unchanged by conversion of the requested
assignment. Its initial context need not be R-valid.
A finite list of joint judgments in one context has simultaneous
answers. Get one answer in Γ₁, then answer the next request
starting at Γ₁. Lift the later R proof back to Γ₁ by using
its variables at their reduced declarations. Iterate. No
narrowing of an R proof is being assumed. Whenever we refer
to a reduced R-valid context it has the original names, and
ordinary context conversion applies.

Consider the following statement, called J here. Require
the **initial Γ to be R-valid** in (74).

    If m:T is joint and Γ ⊢D T:e, some reduct n of m has
    Γ ⊢R n:U and Γ ⊢R U:s for some U ≡ T and sort s.             (74)

This is precisely the open property of §24, universally
quantified. In one direction take M=q b. In the other
use (47) on T:e. With its normal locals Λ representing Γ,
parameters Z and normal E:e representing T, set

    B = ΠZ.ΠΛ.e      q₀ = λf:B.f q Γ      b₀ = λZ.λΛ.E .

The variables denoted by Γ are supplied in order. As in
§25 the three normal inputs have the required R typings in
every R-valid reduct of Γ by domain joins. The term q₀ b₀
reduces to T. If m initially lacks a compatible R assignment,
first take a joint answer, use §24 on that answer and lift
back to Γ. Joint recovery persists after such a choice.
This proof uses neither Six nor sorting of T by R.

### Two consequences of J

The first concerns a variable followed by arguments. Suppose
Δ is recoverable, F:C is a fresh last variable at a
closed normal type of R sort e, and

    Δ,F:C ⊢D F v : U          Δ,F:C ⊢D U:e .

Take joint arguments v with the required successive ordinary
types. Then λF:C.F v is joint at ΠF:C.U. Indeed F v is
joint, by simultaneous answers, variable inversion and domain
joins. On any requested reductions of Δ and v take an
R-valid context response and apply J **there** to the
remaining joint call. Its sorted assignment has some sort s.
To introduce the lambda we need the formation rule with
that s. Since C has R sort e, (e,s,e) suffices.
There is no cofinality premise on U. This argument also
allows the variable to have no arguments.

For the second consequence take an ordinary telescope Z over Γ
with E:e in D there and ΠZ.E joint at e in Γ. Let ρ be a
list of joint values for Z in R-valid Γ. Each value needs
its ordinary type only **after** the earlier values have
been supplied. Suppose

    E[ρ] ⇀* e→N         Γ ⊢D N:e .                                (75)

Then **some reduct of N has an R sort**. In Γ,o:S, with
S=ΠL:e.L as in §25, use

    w = o (ΠZ.E) ρ e .

Take simultaneous responses on ΠZ.E and ρ after any
request, in a common R-valid context below Γ. Lower the
assignment of the first argument to e using its joint
response. Starting with the resulting ΠZ′.E′ as the
assignment of the first application, join each domain
with the corresponding argument assignment and keep the
return. The assignment E′[ρ′] still reaches a product
with domain e and return below N by confluence.
This proves joint recovery of w at N. In every R typing of
every reduct of w, variable inversion bounds the penultimate
assignment by E[ρ′] for the then current list ρ′, hence
by E[ρ]. The last argument and first-product factorization
bound every final assignment by N. Now apply J and remove
o by strengthening. The R-sorted assignment itself is below
N. This proves (75). Here and below the path ⇀* uses only
weak-head steps and stops at the first product.

### A first instance of the composition result

Suppose Γ is R-valid, Γ,Δ is recoverable, b:T joint
there, and T has some ordinary sort. Take any ordinary supply a for Δ by
joint values in Γ. Under J **some reduct of b[a] has
an R assignment convertible to T[a]**.

Indeed take Q and O for Γ,Δ and T as in (51). Use

    P = ΠΔ.e             H = Πf:P.ΠΔ.f Δ
    B = O((Γ,Δ),b)       F = λΔ.e→B .

Here H has joint sort e in Γ. After arbitrary changes, join
both copies of the telescope and choose a common R-valid
response with Γ. The variable f then takes the exact
variables. Similarly F is joint at P by (73) and the
exact test of §53 applied in the recovered context. Use
(75) with ΠZ.E=H and ρ=(F,a). The first product in
F a is exactly e→O((Γ,a),b[a]). The return has ordinary
sort e. Invert a sorted response to it by (51). Reductions
on the extra written copies of a change none of the
required comparisons. This proves the assertion. If Δ
is empty read F a as the displayed product itself.

If T:e in D, apply this also to λd:e.b, joint by applying
J to b after each joint request. The argument at the end
of §23 then gives a **sorted** assignment on a reduct of
b[a]. In particular we do not have to infer the cofinal
sorting of T. Section 64 removes this last restriction on
the sort of T and allows **composition even when b[a] is
not known to be joint**.

## 64. Finite composition with a joint template

Here is the nested version. The assumption is exactly J
from (74). Unlike §27, **none of the input terms, contexts
or templates need be normal**. What replaces normality for
a template is joint recovery, including requests on its
declarations.

Use recoverable contexts Γ and ordinary judgments m:T
with an ordinary sort for T, in the same mixed table.
Define the following class by finite derivations.

1. Use joint m:T.
2. Allow ordinary conversion and application at dependent
   products.
3. Take any recoverable Δ, joint Δ ⊢ b:B and ordinary
   Δ ⊢ B:s. For each variable in Δ, give a value in the
   class in Γ at the corresponding declaration with the
   preceding values supplied. Call the list σ. Include
   b[σ]:B[σ].

The telescope in 3 can contain a copy of Γ supplied by
its own variables. As in §27, there is no requirement of
generic agreement before the earlier values are supplied.

**Theorem.** J is equivalent to the following assertion.

    For every m:T in this class in R-valid Γ, some m ↠ n
    has Γ ⊢R n:U and Γ ⊢R U:p for some U ≡ T and sort p.         (76)

Moreover the class is closed under weak-head steps, keeping
the ordinary assignment. Only the base Γ in (76) must
be R-valid at the start. Thus one may first prescribe any
finite number of such steps in (76). The conclusion can
also be applied to each requested change of a joint template
or joint input **before** composing. This does not assert
recovery after arbitrary reductions inside a composition.

For example, under J in R-valid Γ take a hidden product
exposed by
a program in the class at sort e. If its first product is
e→N, **some reduct of N has an R sort**, even without a
specified ordinary sort on N. Use closure at the exposed
product and invert its recovered typing. This also works
for a dependent product retaining its binder, with the
reduced domain in the answer. The nonnormalizing product
of §29 belongs by rule 1 in ★, although none of its
reducts satisfies the syntax test in §28 for the older
class.

### Codes with joint actuals

Necessity of J follows by rule 1. Assume J. Work in R-valid Γ.
Use a code as in §27 with one change. Over a closed normal R-valid
telescope Z use a normal N judgment

    b:X         with X:s also in N ,

and take a list ρ of **joint values in Γ** supplying Z
in the ordinary sense. The value of the code is b[ρ].
We say it is at T if X[ρ] ≡ T. All the comparisons of
types here are ordinary. Independent telescopes can be
concatenated. By (47) every ordinary m:T as above has
a code at T with value reducing to m. Use Z and the
normal locals of (47) together, supplying q and then
the variables of Γ. The latter are joint by recoverability
and lookup. When representing T itself at a sort s without
an axiom, allow the normal expression at s from (47)
as a **type** without requiring any sorting of s.

**Change of type.** Given also normal Y:r in N over Z
with X[ρ] ≡ Y[ρ], take

    C = ΠZ.e→X                       q_c = λF:C.F ρ
    c:C→(e→Y)                        b* = c (λZ.λd:e.b) e .

Here c is added at the end of Z. Then q_c is joint at
its required specialized declaration. Indeed C is closed
normal of R sort e. The call F ρ has ordinary assignment
e→X[ρ] of sort e. Use the first consequence of J in §63
to abstract F. The assignment C→(e→X[ρ]) converts to
the required one. This is the step that allows already
supplied terms without a normality or cofinality assumption
on the specialized X. The normal neutral b* has the
literal generic assignment Y in N. Its new value reaches
the previous one by weak-head steps alone.

**Application.** Two codes for compatible ordinary operands
give a code for the application up to these head steps on
the operands. Represent the ordinary product by a normal
one in N using (47) on its formation premises, over a
fresh block with its own joint supply. This gives a
generic Πx:A′.B′ with the same rule and with the two
fields reducing to the required fields after supply.
Change the first code to that product and the second to
A′. Apply the resulting neutrals. Substituting a neutral
into the normal return gives a normal N-sorted assignment
as in §52. Thus the new value is f₁ a₁, where f₁
and a₁ reach the two previous values by head steps.
This is **not** yet exact delivery of the argument.

### Delivering an unchanged argument

Use Send(T,m)=ΠR:T→e.(Πv:T.R v)→R m as in §27.
We construct for each judgment of the class a code at
Send(T,m) whose value c has

    c R k ⇀* k m                                                     (77)

for fresh R,k, stopping before using k. The prefix still
works at arbitrary replacements for R,k and with further
arguments on the stack. For a joint value m, represent
T by T′ as above and add one variable y:T′ with actual
m. The normal term λR:T′→e.λk:(Πv:T′.R v).k y gives
(77) directly. Conversion preserves (77).

Here is the proof for rule 3, given (77) for all actuals.
First take any **joint** t:U over Δ with U of ordinary
sort e. There is a code reaching literally t[σ] by
weak-head steps. Induct on the length of Δ. At zero,
the value itself works as a joint input at a represented
type. For Δ=Δ₀,x:A, σ=ρ,a, apply the preceding length
case to

    λx:A.λd:e.t        : Πx:A.e→U        in Δ₀ .

The judgment is joint. A request on the two annotations
and body gives a request on Δ,t. Take a joint response
and apply J at t:U there. Its R-sorted assignment gives
the introduction at d by the mixed rules, then the one
at x, with final product sort e. The prefix Δ₀ is
recoverable by restriction.

Apply the sender for a to a code with value convertible
to λx:A[ρ].e→U[ρ] and to the code given by induction
for the displayed lambda. Finally supply e. In (77) the
family is discarded. The other input is called as head,
so any delays from the application construction are
consumed. The last dummy is also discarded. The resulting
head path reaches exactly t[σ]. These applications are
ordinarily typed by comparing the sender family with the
displayed product after ρ. No step is needed in a or
inside the lambda body.

For the actual template b:B, do not assume B has sort e.
Represent the declarations Δ by normal locals Λ over Z
with closed q as in §52 and B by B′ at its ordinary sort.
Form

    D = ΠZ.ΠΛ.Πv:B′.ΠR:B′→e.Πk:(Πw:B′.R w).R v
    j = λZ.λΛ.λv:B′.λR:B′→e.λk:(Πw:B′.R w).k v
    l = λh:D.h q Δ b .

All the indicated products ending at the displayed predicate
form by the mixed rules. D and j are closed normal with
R typings D:e, j:D. In Δ the ordinary target for l is
D→Send(B,b), of sort e. By the first consequence in §63
it is joint. Indeed the actual variables of Δ are joint
and b is joint by hypothesis. This avoids requiring B
itself to recover under Δ.

By the length induction a code can now reach l[σ] by
head steps. Apply it to a code with value j itself, using j
as a joint input. The head contracts l and then the lambdas of j
accepting q, the supplied values and b[σ]. On R,k this gives k (b[σ]) with b[σ] **unchanged**.
A delay on j disappears since l uses it as head. This is
(77) for the template.

For ordinary application, use the normal representative
Πx:A′.B′ above. Extend its telescope by f:Πx:A′.B′,u:A′
and use the normal template f u at B′[u/x]. This judgment
is joint by normality and its R typing. Give the original
block its joint actuals with their senders, then give f,u
the two values with senders by induction. They have the
required ordinary types after the preceding supply. The
template construction just proved gives (77) for the
**literal application**, even if applying the two operand
codes directly would have left delays in the argument.

### Reading a sorted assignment

As at the end of §27 take a normal representative m′:T′
with T′ sorted in N, on an independent block. Change the
code of (77) to an exact generic assignment Send(T′,m′).
Use this neutral with the two normal arguments

    λu:T′.e          λu:T′. e→τ(T′,u) .

After the first argument reduce the assignment to
(T′→e)→e. Thus the expression E after both arguments
is normal of R sort e, even though the first application
can have a nonnormal intermediate assignment. Close over
the whole normal telescope. For the combined supply ρ,

    E[ρ] ⇀* e→τ(T′[ρ],m) .

Apply (75). Invert a sorted reduct of τ through its
variable-headed call and λd:e as in §23. This gives
precisely (76), since T′[ρ] ≡ T. We have not reduced
a response at an earlier term across arbitrary beta steps.

### What can be demanded in advance

An exposed lambda in the class can be opened as a joint
template with its earlier inputs already supplied. To see
this, treat a joint term as a template on its own context
with identity supply. Pass conversions and chase a template
that is just a variable into its supplied class derivation.
Otherwise a literal lambda must be a template lambda
λx:A.b. Its ordinary product converts to the indicated
type after supply. By requesting reductions in A and b
in the joint judgment and inverting the R response, its
context extended by x:A is recoverable and b is joint
at the ordinary return. Importantly, A need only
have an ordinary sort at the start. The extended telescope
is used in rule 3. Only (76) needs an R-valid base.
At a root contraction append the argument to the list by
ordinary product comparison. Its type need only fit after
supplying the earlier slots.

For a step within the operator in rule 2
use closure on the smaller derivation. For a template,
a head step already present in it preserves joint recovery.
If the step first appears after substitution, the generic
template is a variable with a nonempty list of arguments,
or just a variable. All those generic arguments are joint
at the successive ordinary domains. Request each change
in that argument and context, recover the whole spine
and use variable inversion. Each assigned domain converts
to the one read from the declaration at the earlier
arguments, so it also converts to the ordinary one. Use
the substituted argument templates in order with the
supplied head. When this head is a lambda use the
opening just proved, otherwise follow its own head step
in its smaller derivation.

This proves weak-head closure. It also shows that in
a variable-headed spine in the class each argument is
itself in the class. Split applications from rule 2 and
then use the same template argument, chasing any variable
image. Hence one may also follow steps inside arguments
of such a spine by reapplying rule 2 with ordinary
conversion for later inputs.

The result does **not** permit a new call below a lambda
to be contracted just because its supplied operator is
joint. Opening the lambda gives a body in a larger context.
After a new contraction we have a composition there.
It may lack the joint property needed to abstract the body again.
If J holds but historical EP fails, in particular a lost
reduct of the closed g ι of §55 has **no** reduct in this
class at e. The initial call belongs, as do all its head
reducts. A remaining problem is to handle reductions that
leave the class, specifically the use of a reassembled
binder as data in a further call.

### Checks

[The controls](../experiments/overnight-identity-r2/nestedjoint.py)
use Δ=X:e,y:I(e) X and b=I(I(e) X) y. Supply I(e) e and
I(e) (I(e) e). The second value has type e. This does not
convert to I(e) X before supply, nor reduce back to the
specialized written declaration after supply. The script
checks all six states of a closed selector template including
its annotations. For the first observation it checks all
144 combinations of independent reductions of the written
inputs to o, and membership of their inferred returns in
the 60 reducts of the original observation. In the nested
test the first product appears after 15 head steps, or 16
with an extra delay on the operator, still 16 when delaying
the discarded family too. All five redexes of the intended
payload remain. An extra identity on the payload changes
the first product despite conversion. These are positive
controls in ★.

I checked the critical bound used in (75) on stdin in
Lean 4.33.1 with the earlier Pair and TwinStream imports.
Start at a variable with its lookup type. For an arbitrary
list expose each successive product by Head, instantiating
its return at the written argument. If the last exposure
gives e→N then for **every reduct** of the variable call
with final additional argument e, **every** R assignment
reduces from N. The proof used (in the terminology of the
library) Pair.appInv, Head.factor and reduction under
instantiation. It allowed any specification. The axiom
report for this implication was `propext`, `Quot.sound`.
Neither J nor the general composition theorem has a Lean
certificate here.

## 65. Closing variables without fresh tags

This gives a way to take **any** instance of the first
failure in §7 into closed syntax. It also gives a closed
test for J. No positivity assumption on either problem is
needed. The inputs used for closing never become lambdas.
Even two variables of the very same type can receive
**identical** closed terms.

The first part uses any PTS. Compare the
[earlier reflection argument](2026-12-14-neutral-reflection.md#why-the-substitution-reflects-typing).
That result uses normal images and a raw map back to the
variables. Here we use an ordinary typing on the source side.
We will recover an R assignment convertible to the requested
one, and exact sorts. The direction of assignment reduction
will matter separately.

### Cancellation for two assignments

In any specification, for any raw substitution σ,

    Γ ⊢D m:T       Γ ⊢D m:U       Tσ ≡ Uσ
    imply T ≡ U .                                                  (78)

Use [SortPaths](../formal/FrontierResearch/SortPaths.lean#L23-L97).
Its comparison on T,U has three possibilities. They convert
already, or they convert to literal sorts, or they convert to
products with convertible domains and compared codomains.
For completeness the comparison follows by induction on m.
Lookup agrees. Axioms and formations end in sorts. Lambda
introduction adds the same domain. At application, two
compared product assignments have compared codomains by
product injectivity and exclusion of a sort. The comparison
is stable under substitution and conversion on either
side. Substitute the same argument in those codomains.
This is all the information needed here from SortPaths.

Induct on the comparison. In the sort case substitution
cannot make distinct sorts convertible. In the product
case conversion after substitution gives conversion on
the returns after lifting σ. Use induction there, then
the original domain agreement. This proves (78). It would
be false for unrestricted terms T,U.

### A projection of R proofs

Let Δ be R-valid. For its variables xᵢ:Aᵢ take terms
σᵢ in a target Θ with these properties, also after
weakening under additional binders.

* Every reduct of σᵢ is an application or a variable.
* Every R assignment of every reduct of σᵢ reduces from
  Aᵢ[σ]. Only the earlier images are needed here.

A representative of t is t with each xᵢ replaced by an
independently chosen reduct of σᵢ. Keep any extra local
variables. Assume local declarations in the target
represent those in the source. The two contexts including
their locals must be R-valid. If t is ordinarily typable in
the source, then

    any R proof of a representative at W gives an R typing
    of t at some V such that W represents V.                       (79)

There is no assumption that the representation is injective.
Every reduct of a representative represents a reduct of the
original. Indeed a step inside an image changes the image,
and a step outside projects to an original step. Images cannot
become lambdas at a boundary. Substitution for a local binder
respects representation, also when an image is copied or
erased. Literal products and sorts reflect their constructors.

Use local R trees as in §59. Induct on the actual tree with
the chosen source t. If t=xᵢ, use the second assumption
and project the assignment reduction starting at Aᵢ[σ].
Use lookup at xᵢ and reduce to the projected assignment.
A local variable uses its represented declaration. An axiom
or a formation uses the same sorts, since a representative
which is a sort reflects that sort. Assignment reductions
project as above.

At an application t=f a, inversion and induction give R
typings of f at Πx:X.Y and of a at L. The **same actual
domain** represents X and L. Thus Xσ ≡ Lσ. We cannot
simply infer X=L. In the original ordinary typing let
the domain be D. Then X ≡ D by the common-domain result
of SortPaths on f. Hence Lσ ≡ Dσ. Now a has both L and
D in ordinary typing, so (78) gives L ≡ D. Join X and L
by reducing the domain alone on the function side, and the
argument assignment on the other. Keep Y unchanged. The
result Y[a/x] is represented by the actual instantiated
return, as needed.

At λx:A.b, first reflect formation of its domain and enter
at A. The ordinary typing supplies typability of b. Induction
gives a body assignment V represented by the actual return
in the introduction. We must also reflect its R sorting.
V is ordinarily sortable by regularity unless it is a
literal sort. In that case the actual return is that same
sort, so its sorting in the introduction gives an axiom.
Thus the induction applies to **this chosen V** as source
for the return sorting. Use its exact sort and the original
formation rule to introduce the lambda. This completes
(79), including all stores and the potentially ambiguous
application case.

If t:T in D and W ≡ Tσ, (78) now gives V ≡ T. If W is
a literal sort, V is that very sort. Neither assertion
needs functionality.

### A single closed replacement rule

Now use e:e and the mixed rules. In §62 change Q to
S=ΠL:e.L. Call the resulting term O. All the typing
calculations and the head paths there use only the
closed result type. The same finite graph check gives
R type S on every reduct. In particular O has no lambda
reduct. Define, for any written A,

    c(A) = O (e→A) e .

If A has an R sort, the mixed rules give e→A:e, hence
c(A):A exactly in R. The same implication holds in D.
Every reduct of c(A) is an application. For (79) we need a stronger
bound, even if A has no R sort.

**Product bound.** For a literal product P, every product
assigned in R to any reduct of O P reduces from P. Invert
the application at O′ P′. Every product assignment of O′
converts to S. Indeed compare it with S as above. At the
end of S the bound variable cannot convert to a sort or
product. Thus the return B of that assignment reduces to
its bound variable. We must bound a product reduct of
B[P′]. Since P′ is a product, this reduct is a representative
of a reduct of B, representing the bound variable by
reducts of P′. A product at the root can only come from
the variable. A generic product would contradict B reducing
to the variable. Thus the requested product is below P′
and hence below P. Applying this result to e→A and then
inverting the application to e shows that **every** R
assignment of every reduct of c(A) reduces from A. All
these facts persist under weakening.

For any ordinary Δ=(xᵢ:Aᵢ) put

    σᵢ = c(Aᵢ[σ₍<ᵢ₎]) .

The images are closed. They give an exact ordinary substitution
by prefix induction, and an exact R substitution when Δ is
R-valid. Every image meets (79) by the product bound.

**Consequences for an ordinary t:T in R-valid Δ.** The
following tests are unchanged on passing to the empty
context with tσ,Tσ.

* Existence of an R assignment convertible to T.
* The same test requiring that assignment itself to have
  an R sort.
* Existence of an R typing at a prescribed literal sort,
  when that is the ordinary target.

Each equivalence also holds when asking about **some
reduct** of t. Forwards use exact substitution. Backwards
project the reduct, use ordinary subject reduction, then
(79) and (78). For the sorted version reflect the sorting
of the chosen assignment as in the lambda case above.
Even unqualified existence of an R typing reflects.
Nothing here says that a specified nonliteral T can be
recovered exactly.

### Requests on the declarations

Now allow Δ to start merely ordinarily valid. The following
statements hold in both directions.

1. Δ is recoverable iff all σᵢ handle their declared images
   Aᵢ[σ] in the empty context.
2. For recoverable Δ, t:T is joint iff tσ handles Tσ in
   the empty context.

Suppose first that t:T is joint. A request on tσ can
be continued to dⁿ(tσ), for some n. By
[C042](../research/claims/C042.md) and neutrality this is
dⁿ(t) with the closing substitution for dⁿΔ using dⁿO
in all copies. Indeed complete development commutes with
the neutral substitution and acts componentwise on
O (e→A) e. Request dⁿΔ and dⁿt together. Take the R-valid
reply Δ′ and the R-typed further term t′ of (73). Close
at Δ′ using dⁿO as above, which still has type S in R.
The new list reduces from the developed list by prefix
induction. This gives the required response after the
original request, joining its assignment with Tσ.
For a recoverable Δ each variable is joint by lookup.
This also proves the forward direction of 1.

For the reverse of 2 request changes on Δ and t. Continue
the former to a valid Δ′ by recoverability. Write σ′
for its closing images using O. They reduce from σ.
Ask for handling at the requested term with σ′ supplied.
Project the response to Δ′ by (79). The assignment converts
back as in (78). This is (73).

For the reverse of 1 induct on the prefix. For a last
x:A choose a valid response on the preceding declarations
and use its images σ′. Given also A ↠ A′, request
O (e→A′[σ′]) e on the last image. Any typed response
sorts a reduct of A′[σ′], by inversion of the two
applications and the product, removing its unused binder.
Project the reduction and the R sorting in the recovered
prefix by (79). This gives the last valid declaration.

In particular J of §63 is equivalent to its **empty-context
restriction**, without §25's extra variable. For the reverse
implication close any joint input of (74) by 1 and 2,
apply the closed test and reflect its sorted assignment.

### Tests and limits

The earlier Lean 4.33.1 imports were used on stdin for
three questions. The changed C018 term passed
`Certify.sound` at 28 for the exact type S in ★. For
any B reducing to variable zero, every product reduct of
B[P] reduces from the literal product P. This latter check
used weak-head standardization and lifted each head step
back through the product substitution. The check of (78)
used the comparison proof in
[SortPaths](../formal/FrontierResearch/SortPaths.lean#L1-L85)
with a separate induction on the comparison. Both general
checks allow arbitrary specifications or raw syntax as
appropriate. Each report listed only `propext` and
`Quot.sound`. The projection and closing arguments are
informal.

[The controls](../experiments/overnight-identity-r2/closecontext.py)
check the graph for O and eight reducts in a small
synchronization test. For the finite assignment checks use
o:S, then exact substitution by O. The table of §52 permits
both e and the top sort at X→p for X:e, before and after
closing. To see the limit put

    L(u) = (λv:e.e) u          x:e, y:e, w:L(x) .

The assignment L(y) of w is ordinary but unavailable in R.
Its only possible R assignments are L(x) and e. Closing
makes L(x) and L(y) identical because the two images are
identical. The closed judgment holds exactly. In the open
one the allowed last expansion works through e and the
R sorting of L(y). Thus requiring an exact return in (79)
in place of representation and conversion would be wrong.

## 66. One identity change strictly inside a closed neutral input

Use Ω⁺ for universal historical EP, or separately ★ for
EP there. Return to the first declaration test of
[C106](../research/claims/C106.md). To keep the name J
for (74), write

    L₁ = ΠX:e.ΠF:X→e.Πx:X.F (I(X) x)
    L₀ = ΠX:e.ΠF:X→e.Πx:X.F x
    r₁ = O (e→L₁) e             r₀ = O (e→L₀) e .

Both rᵢ are closed and never expose a lambda. The change
r₁ → r₀ is one step **in an argument to an operator that
never exposes a lambda**. Every reduct of r₁ has type L₀
in R. Until the indicated step it also has type L₁.
Indeed every reduct of O keeps S and both products have
R sort e, with L₁ ↠ L₀. No reduct of r₀ has type L₁
in R, by the product bound of §65 and normality of L₀.
Both inputs handle L₀ and belong to the lower class of
C033 there by neutrality, even on all further lists of
handled arguments. Both satisfy L((h:L₀),–) of §51 by
the neutral input fact. Thus it is the **surrounding
expression** that needs attention.

**Theorem.** Historical EP is equivalent to the following
claim. For every h:L₁ ⊢R b:e with just one occurrence
of h, some reduct of the closed b[r₀/h] has an R typing.
In this test b[r₁/h] already has R sort e. It keeps that
sort under arbitrary reductions inside the displayed O
before the indicated step. No condition is imposed on
reductions of b.

Indeed b has ordinary sort e under h:L₀ by context
conversion. Close by r₀. Both historical endings would
give R sort e at this literal target. On the other hand,
even **one** R typing on a further reduct reflects by §65
to an R typing on a reduct under h:L₀.

Here are the one-use data for the converse. On an EP
failure take the closed X,Y and C(z) of
[C095 as used in C106](../research/claims/C106.md#how-a-failed-change-reaches-these-exact-types).
X,Y have R sort e and convert. C(z) has R sort q at z:X
and no R-sorted reduct at z:Y. Set

    F = λz:X.e→C(z)             M(z) = C(I(X) z)
    b = Πz:Y.τ(M(z), h X F z e) .

At z:Y join the input domain but keep the output of I(X).
Thus M(z) has sort q by exact substitution. Under h:L₁
the call has assignment M(z) by reduction. The formation
of τ uses (e,q,e) at e→M(z) and then the mixed rules.
Under h:L₀ any R typing of a reduct of b would yield an
R-sorted assignment for a reduct of h X F z e, by the
λd:e premise inside τ. Reopen z:Y at its original
declaration as in §23. Variable inversion bounds every
penultimate assignment by F z, whose first product is
e→C(z). Thus the sorted assignment is below C(z).
Remove the extra binders as in §55, a contradiction.
This proves the converse.

No failure is claimed. If λh:L₁.b handles its product
assignment in such a test, the neutral input fact solves
the test straight away. The theorem does not promise that
property of the enclosing abstraction.

## 67. What the two closed identity tests decide

We can remove the extra variable of §62 **for the precise
question J in §63**. A pointwise statement explains the
difference. Use the mixed rules and either family

    A(X)=X              or              A(X)=K X .

Here G=H→e and H=ΠX:e.X→X as in §1.
Let g:G be closed normal in R. Write ι for the identity
of §1 and M=g ι. Let u be closed, ordinarily of type A(M)
and handling it. Use (72) with a **direct** argument u in
place of v and a direct variable z in place of z e. Thus

    J_p = Πj:G.Πw:H.Πz:A(j w).Πr:(e→e). r τ(A(j w), p (j w) z)
    l₁  = λs:e.e→s                     l₂ = λs:e.(e→s)→e
    m   = λd:e.h g ι u l₁ e             b = h g ι u l₂ m
    D(g,u) = λp:P_A.Πh:J_p.b             : P_A→e .                 (80)

All terms including D(g,u) are now closed after the displayed
binders. Both copies of u can change independently. D(g,u)
handles its indicated type. The following two statements
are equivalent for each such pair.

1. D(g,u) i_A handles e.
2. λd:e.u handles e→A(M).

Thus even the apparently simpler requirement on an unused
binder is a test of the sorting of an inferred assignment.

**Proof.** Condition 2 says exactly that after any request
on u some further u′ has an R assignment U convertible to
A(M) with U:s in R. Use introduction at e and (e,s,e)
or invert the lambda and substitute e for d. The same
reasoning works without requiring requests if we ask only
for a suitable reduct.

For D(g,u) itself join the two copies of u below any
request and get a compatible R assignment by handling.
For the K family align any copies of K by confluence.
These are all changes. In the specialized assignment of
h, A(M) has R sort e since M:e in R. Lower only the
domain of p M to accept the recovered u, keeping the
return A(M) exactly. Thus τ(A(M),p M u) has sort e,
and m and b type as in §61. The generic uses are exact.
This also gives the starting R typing when u already has
a compatible R assignment.

The call on i_A reduces to the product with τ(A(j w),z)
in the declaration. By confluence and invariance of
handling we can work at this product. For necessity request
any chosen reduction of u in both written copies. Invert
an R-sorted response through the introduction of m. By (72)
it sorts a reduct of τ(A(M),u′) with u′ below the request.
Changes in the copy of K specialize to reductions of A(M).
In that τ the variable-headed call to the inner k survives.
At the lambda it takes, the introduction must have a
sorted body assignment convertible to A(M), by comparison
with k's domain. Drop the unused variables as before.
Conversely, align the two copies of u and any copies of K.
Use 2 for the common u request. With U as above, type the
inner lambda at e→U and join with e→A(M) at the call
to k. Thus the specialized τ has R sort e. The two
occurrences of h can use the same reply for u. Form m,
then b and the product exactly as in §55. This proves
the pointwise equivalence. A lost product request has
ordinary sort e, so neither historical ending could repair it.

### Universal strength

**Theorem.** For each of the two families separately the
universal assertion 1 for (80) is equivalent to J. One
may also require u initially to have an R assignment
convertible to A(M). For the K family one may further
restrict u to closed neutral terms.

If J holds, apply it to every requested reduct of u. Each
still handles A(M) and this type has ordinary sort e.
This gives 2. For the converse, by §65 we need only
closed handled u:T with T:e in D. We can first choose
a reduct with a compatible R assignment. Use (47) as
in §55 to obtain a closed normal g:G with M=g ι ↠ T.
Thus u also handles M. In the first family 1 immediately
gives the sorted assignment required in (74).

Here is how to change the type to K applied to an index
without assuming that T or M handles e. It is useful even
when u can itself expose a lambda. With Z below denoting
a list of generic binders put

    Z = j:G, w:H, z:j w             B = ΠZ.e
    R₀ = Πf:B.ΠZ.f j w z
    F = λZ.e→K (τ(j w,z))          N = τ(M,u)
    ν = O R₀ F g ι u e .                                          (81)

R₀ and B are closed normal of R sort e. F has type B in R,
also after every reduction, since only K changes. The
first product of F g ι u is e→K N. The new ν is closed
neutral and has ordinary type K N. In R one may supply
u at a compatible assignment by lowering the domain
M to a join. The same calculation under independent
changes proves that ν handles K N. The actual assignment
uses the then current copies of K and u. Importantly,

    every R assignment of every reduct of ν is below K N.

Use the product bound of §65 at O R₀ when supplying F.
Thereafter use the variable-spine argument with that
first bound. The penultimate assignment is below F g ι u,
and first-product factorization gives the result.

Now obtain a closed normal g′:G with g′ ι ↠ N, using
(47) on the **ordinary** N:e. Only conversion is needed
here. Apply 1 and 2 to g′,ν for the K family. A sorted
assignment below K N sorts a reduct of N by application
inversion, since K never becomes a lambda. Inverting
that τ gives a sorted assignment convertible to T for
some reduct of u, proving J.

The reduction also preserves the demand after *every*
request. For necessity request that reduction in the
single u of (81) and repeat the bound with that u.
Conversely, after a request on ν choose a further u′
with a sorted compatible assignment. Then τ(M,u′)
has R sort e. The call with that u′ has an R-sorted
assignment K′ (τ(M,u′)) using the current K′ in F.
We used the initial R sorting of M. No cofinal sorting of
M is needed.

### Scope and controls

For either family, success of **all** the particular closed
applications (80) is now exactly J. Success for **all**
closed handled operators of that type would imply J.
The converse is open. Allowing all R-valid contexts for
the latter test gives historical EP by §61. In particular
§66 does not fill the gap. There the term to be supplied
always handles its type, but the abstraction containing the
changed declaration need not be available as a joint input.

[The finite checks](../experiments/overnight-identity-r2/closedtests.py)
work at o:S and c:e→e, before exact substitution of O and
K. Counts refer to those open calculations only. For §66
use X=Y=e and C(z)=z. All four states reachable from the
initial term pass, including both states reachable from the
changed term. For (80) use

    g = λp:H.p e e         M = g ι           u = M
    t = p G g p            N = τ(M,M) .

Here M:e in R and M:M in D by conversion. A proposed
g′=λp:H.τ(t,t) fails. In the generic context t has type e,
and its normal variable-headed expression cannot convert
to e. The second argument needs type t. Instead take
g′=λp:H.τ(e,t) for (81). Then g′:G in R and g′ ι and
N meet at τ(e,M). Neither reduces to the other. This
tests genuinely delayed agreement at the changed index.
Each application (80) gives 64 states, of which 16 are
reachable from the product after the identity calls in
its declaration. All have R sort e. These positive controls
do not exhibit a loss. The results of §§66–67 are
ordinary arguments only.

## 68. Which variables must a surviving identity call use?

Return to §7. A new contraction under a binder was the
obstruction at the end of §64. Here is an **unconditional**
way to perform such contractions in the identity test. It
applies even if a later application will substitute for
the binder in a stored type. In particular we need neither
J nor Six. We give the argument first for selected calls,
then for arbitrary requests under the condition of §70.

Use any table with e:e and both mixed rules, including
non-functional ones. Take R-valid Γ, and put

    Δ = Γ,p:P       A(X)=X  or  A(X)=K₀ X
    P = ΠX:e.A(X)→A(X)         i = λX:e.λz:A(X).z .

In the second choice K₀ is any reduct of K from §62.
Thus i has R type P. In the first choice i is exactly ι
of #137. Call binders **inside the subject** local. In
particular p is outside these binders. Older variables
mean the variables of Γ.

### Selected calls

Start with an ordinary Δ ⊢D m:T which handles T in Δ.
Independently choose calls in m for the following changes,
including in annotations. Unselected occurrences just get
ordinary substitution of i for p.

    p D          becomes    λz:A(D′).z
    p D u        becomes    u′ .                                  (82)

Primes apply the same instructions inside the retained
argument. In the second line D and the partial call are
discarded. These changes are genuine reductions after
substitution. Do not select any *new* call that these
instructions may expose.

At each selected second line require that A(D) have
**no product reduct in the generic syntax**, with p
and all locals still variables. Also require **either**

* D has a reduct using only older variables, or
* u has a reduct using no locals. It may still use p.

Free variables are meant in both conditions, at the
position of the call. A term convertible to one with the
stated restriction has such a reduct by confluence.
There is no condition on the first line. Calls can be
nested to arbitrary depth.

**Theorem.** Some reduct of the result of (82) has an R
assignment convertible to T[i/p] in Γ. A literal sort is
recovered exactly. If after every request in Δ on m the
reply can be chosen with an R assignment itself of R sort q,
the new reply can also be chosen with an assignment of
that very sort. Only the initial ordinary judgment and
the indicated handling in the fixed Δ are required. The
context after the substitution is exactly Γ.

The no-product test concerns the old type. In the first
family it can become a product after substituting i. In
the second family the no-product test is automatic. Thus
for the second family the uncovered calls have both a
value which cannot get rid of its locals and an index
which cannot get rid of p and the locals together.

### What can be moved out of a binder?

We need an observation slightly stronger than the instance
of (78) obtained by closing and weakening back. In any
specification and for arbitrary raw σ,

    Θ ⊢D a:C     Θ ⊢D a:B     Cσ ≡ B     imply C ≡ B .             (83)

Use the comparison of §65. If C and B convert to sorts,
the former sort is unchanged by σ so they must agree.
If they convert to compared products, their domains
already agree. Product injectivity gives the hypothesis
on the codomains with lifted σ. Induct there. This proof
on the [comparison](../formal/FrontierResearch/SortPaths.lean#L23-L85)
also passed a Lean 4.33.1 stdin test as `unchanged`, with
only `propext` and `Quot.sound` in its axiom report.

Suppose the second condition on u holds at a generic
call in Δ,Σ. By ordinary inversion u has type A(D) there
and D has type e. Reduce u to an expression independent
of Σ. Close the Σ variables in order by c of §65 over Δ,
then weaken back. The expression stays unchanged. By (83)
A(D) converts to A(D₀), with D₀ the closed instance of D
over Δ. In the second family every reduct of K₀ D keeps
that outer application. Hence agreement of the two types
implies D ≡ D₀ also in this case. We can reduce D as well
as u to use no locals. Both reductions can be performed
simultaneously. Their results have the ordinary typings

    Δ ⊢D D₁:e                 Δ ⊢D v:A(D₁) .                     (84)

For instance, obtain these by the same ordinary closure,
subject reduction and conversion. This step would be
unsafe if we simply assumed uniqueness of all assignments.

### When a failed argument has to disappear

Carry the selections as labels on syntax. Under generic
reduction copy, move and erase labels with their occurrences.
In particular a selected full p D u cannot itself be a
beta redex since p is a variable. Internal steps change
the two arguments. Substitution through a local binder
preserves the restrictions, using the same outer reducts.
A beta contraction may create a new p call. It gets no
new label. Projecting any generic reduction after (82)
gives a reduction to the result of the transported selections.
Check the root step by substitution. The selected rules
commute with substitution for a local when labels are
transported, and changes in a discarded field do nothing.
This assertion involves no R typing.

First prepare the whole marked subject **from the inside
out**, making the independence literal. At selections
using the first condition reduce D into Γ. At those
using the second reduce D and u into Δ as in (84).
Previously prepared selections still meet these conditions
after copying, substitution for locals and further reduction.
Use confluence to continue any already changed argument
to the required independent reduct or a reduct thereof.
There are only finitely many original constructors to
process. No new label needs preparation. This first step
may enlarge the term.

Now induct on the size of the **prepared** term. Go
through first-kind selections into u, and stop at each
second-kind selection. Ignore all discarded indices.
The argument fields to be tested are disjoint. Write D₁
for the prepared index. The tests are as follows.

1. For a choice in Γ ask that D₁ handle e in Γ.
2. For (84) ask that D₁ and v handle e and A(D₁)
   respectively in Δ.

If one test fails, request a further reduct of its
offending argument with no compatible R reply. Make all
such requests simultaneously in these disjoint fields.
Take a generic R response on m, with a sorted assignment
too if promised. **No copy of any failed
selection can remain in this response.** In an R proof
of a surviving occurrence, variable inversion on p forces
the index at exactly e and the second input at an assignment
convertible to A of that index. All variables omitted by
the failing argument can be removed. Close the extra local
telescope by exact R substitutions from §65 and, in test 1,
supply i for p. A reduct independent of those binders stays
unchanged. This would be the forbidden reply. This reasoning
works even when the occurrence was copied into an annotation.
It does not infer recovery of an input just from a proof of
an enclosing redex.

For the remaining choices of the first kind, B=A(D₁)
handles e in Γ. For each successful (84),
B=A(D₁) handles e in Δ.
For the K₀ case use §51 on a neutral argument of type e
and the typing of every reduct of K₀. In this latter case v
has the **stronger** responses with assignments of R sort e.
Indeed join a compatible assignment with B. Ask B for
an R:e reply below the join and lower the assignment
to that reply.

For each surviving choice (84), use the stronger assertion
recursively on v and its inner selections. Use v **before**
the generic response on m. It is a proper prepared subterm,
read in Δ. We get w:U and U:e in R in Γ, with U ≡ B[i/p],
and w below the selected translation of v. This choice
serves every surviving copy. The term w may differ from
what a reduction *inside* such a copy would have given.

Treat these second-kind selections as indivisible in the
projection of the generic response. Replace each by w
and ignore internal steps. This is sound for the desired
path. First continue the selected translation of the
prepared subject at each successful second-kind selection
to w. For a failed selection follow the original projection
until it disappears. Steps outside a replacement still
project, since w uses only older variables and its source
has head p. Failed copies cannot be moved into a successful
second-kind selection since its two fields no longer use
locals. The first kind still projects its second argument
recursively. This gives the required reduction of the
subject to the expression used below. Its R typing remains
to be proved.

## 69. Transport through the stored sortings

Here is the R proof needed in §68. We use the idea of
[C031](../research/claims/C031.md#2-keeping-the-new-declaration-available)
on the last field of an assignment. The new point is
that different occurrences with identical old syntax
may have **different selections**, even in the two
premises of one application.

For every remaining full selection we have a fixed type
B in Δ with D sort e and no product reduct. It converts
to A of its current index. At a selection of the first
kind B is in Γ and handles e there. At one of the second
kind we have the fixed R witness w:U, U:e in Γ.
Write Φ for the current projection. In particular for
a second-kind selection it gives w, and neither w nor U
uses a local. Every projected expression converts to its
unselected instance at i. A transported second-kind
selection still satisfies this assertion after any
internal steps, since the old value with i supplied still
converts to w. These properties are stable under
substitution for any local.

Consider an R proof in Δ with further local declarations.
Mark the subject and the local declarations, projecting
the latter to a valid extension of Γ. We allow **any**
such marking with the stated data. The R proof supplies
an R typing of the projected subject with one of the
following assignments, writing V for the old assignment.

* Φ(V) for **some** induced selections on V.
* For V=ΠY.L where L ≡ B, an assignment ΠΦ(Y).U with
  Γ ⊢R U:e and U ≡ B[i/p]. Here the telescope Y may
  be empty, and B is weakened under all the extra binders.

Both answers convert to V[i/p]. For the second answer, if
B reduces to a sort s, always take U=s. Indeed every proposed
U converts to s and hence reduces to it. The old D typing
B:e supplies the axiom s:e by subject reduction. Thus at
any literal assignment the sort is exact.

Use local trees as in §59. In the induction, reduction of an
assignment transports its labels like ordinary reduction
in §68, now with the second-kind replacements fixed.
In the second answer reduce the projected domains as needed.
The terminal L can change but cannot become a product.
Keep U. This handles all final reductions.

### Selected applications

At p D project the argument proof at e. Inversion of both
the application and lookup of p gives this exact sort.
Thus A(Φ(D)) has R sort e, so the new identity has the
exact product with this domain twice. Every old assignment
reduces from A(D)→A(D) by variable inversion. Carry both
copies of the argument selections along this reduction.
This gives the first answer, including when the two fields
are reduced differently.

At p D u, every old assignment reduces from A(D). For
the second kind use w:U directly and the second answer.
For the first kind project the argument proof of u.
Its new assignment converts to B, by inversion on p and
the induction. Join with B and ask for a further R:e
response on B in Γ. The join is a reduct of a weakening
of B, hence itself a weakening. Use the response as U
and lower the new assignment to it. This is the second
answer independent of the locals, even when the argument
itself uses them. If B reaches a sort follow the convention
above. In these cases invert applications before the last
assignment reductions. The required child proofs have
smaller height.

### Ordinary rules

Variables use the marked declarations, with i at P for p.
Axioms and products keep the chosen sorts, extending at
the projected annotation. On a nonselected application,
the projected operator still has a product assignment.
For the second answer this uses precisely the exclusion
of a product at L. Thus the domain comes from a marking
of the old one. Join it with the assignment obtained
for the operand. These two markings need not agree.
Lower only the domain on the operator. The return
receives the *written* projected operand and thereby
inherits its selections. In the second answer U is
independent of the argument. This gives the induction
conclusion by literal substitution with labels.

At a lambda first project the domain sorting and enter
at the projected annotation. For an unchanged form of the
body assignment use its induced selections on the old
codomain sorting proof, obtaining the very sorting required
for introduction. For the second answer the old codomain
was ΠY.L. Project the successive domain sortings in its
formation proof, with the markings just obtained for Y.
To use the very same formation rules it remains to give
U the original sort q of L.

In the generic context L ≡ B, with L:q and B:e in D.
If B has a sort reduct s, then s:q follows by confluence
and ordinary subject reduction. Use that axiom at U=s.
Otherwise q=e. Indeed a common reduct has both sorts.
By [the two-sort lemma](../research/claims/C031.md#1-two-sorts-reveal-the-subject)
distinct sorts would force a sort or product reduct,
both excluded. Thus weakening U:e suffices. Rebuild
the products with their original rules and introduce
the lambda. This prepends just one field to the second
answer. In particular no functionality or isolation of
e is being used.

All calls to induction here are on proper subproofs of
the old local tree, including the formation premises
at introduction. For the stronger conclusion of §68
apply the same argument also to the supplied sorting
of the final assignment. In the second case repeat
the calculation for ΠY.L just given. This completes
the projection and the induction of §68.

The proof does not move arbitrary R proofs between two
convertible contexts. A selection in a declaration can
first affect a lambda **in a proof of formation**. Its
label travels there by lookup, substitution in an assigned
type and reduction. Each such step was needed above.

## 70. The two inputs after arbitrary requests

Keep the families, Γ and Δ of §68. At first take K₀=K
when using the second family. Write d for a complete
development. Suppose that m:T is ordinary over Δ.
Assume the following joint response **only on p and m**,
keeping Γ fixed. After any reductions of P and m we can
continue to P′ of some R sort and m′ with an R assignment
convertible to T in Γ,p:P′.

For arbitrarily large n suppose dⁿm has a further generic
reduct b on which we can make all selections (82) meeting
the two restrictions of §68. Take full applications before
their partial prefixes and ignore discarded fields.
For the first family also require

    no (p D u) a occurs anywhere in dʲm, for any j≥0 .             (85)

Here p is the free variable, not a shadowing binder. It
suffices to have the no-product test at every full call
in those iterates, by ordinary generation. In the second
family (85) holds automatically since K₀ D never exposes
a product.

**Theorem.** Then m[i/p] handles T[i/p] in Γ. In particular
this applies to a hidden product Πp:P.m cofinally sorted
in Γ with ordinary m:e. In that instance the product
responses give the required joint premise in Ω⁺ or ★.
Indeed inversion and ordinary reduction give the second
sort e by isolation. For general tables here require the
indicated response at e itself. There is no condition
on a sorted assignment in the conclusion of this theorem.

### Projecting a reduction request

For the second family use Kⱼ=dʲK and let Pⱼ,iⱼ be the
corresponding product and identity. For the first family
keep P,i unchanged. Let Hⱼ be (82) with all literal
applications selected using that family at j. This is
a raw operation, applied also where the tests on the
two arguments are not known to hold.

Three facts give the required direction of reduction.

1. Substitution for a local after Hⱼ reduces to Hⱼ of
   the substitution. The old selections persist and new
   ones can be contracted. If a partial p call receives
   a further argument it takes one identity step.
2. Hⱼ maps generic reduction to reduction. For beta use
   1. Changes in the discarded D of a full call need no
   step. Inside a partial call use congruence in the
   domain of its identity.
3. At M=dʲm one has d(Hⱼ M) ↠ Hⱼ₊₁(d M). Use structural
   induction including annotations. At a bare p develop
   iⱼ. At a partial call develop its new domain. For
   Kⱼ the outer application in Kⱼ Hⱼ(D) cannot contract.
   At a full call use induction just on u. At an old root
   redex use 1 after developing both parts. At any other
   application the translated operator cannot be a new
   literal lambda. The cases p and p D were already
   treated and the remaining p D u case is (85). Thus
   development acts on the two children. Finish any newly
   exposed p calls after their development.

An arbitrary request on m[i/p] joins with H₀ m.
Continue to a sufficiently late development of H₀ m as
in [§47](#47-supplying-a-list-of-neutral-arguments).
Complete development preserves multistep reduction.
Thus 3 takes the request further to Hₙ(dⁿm) for any
sufficiently large n. By 2 reach Hₙ(b) at a chosen
successful n.

The generic b has the ordinary typing in Γ,p:Pₙ by
ordinary context conversion. It handles T **at this
fixed declaration**. In fact ask the joint premise at
Pₙ and any requested reduct of b. Lift the answer back
by assigning p its further declaration using reduction.
Pₙ has R sort e since Kₙ has its exact R typing. The
tests in §68 still hold with Kₙ in place of K. Apply
that theorem to b. This gives the required R answer
below Hₙ(b), since iₙ ≡ i. No assumption is made about
the selections which might become possible in that
last generic R answer.

### The threshold for a full loss

For a normal generic m in the first family it is enough
to check m itself. In particular if g=λp:H.m is one of
the closed normal candidates of #137 with ⊢R g:G,
the only older context is empty. Inversion gives the
required ordinary assignment m:e and handling there.
Every failure to handle g ι must have a full call in
m with at least one of the following properties.

* D can expose a product.
* D has a free occurrence of p or of a local, **and**
  u has a free occurrence of a local.

Indeed in normal syntax the two independence tests use
just free occurrences. No full call could have a third
argument without the first property. For a nonnormal
generic m, take the contrapositive of the theorem with
(85). Beyond some n **every** further generic reduct of
dⁿm fails at a full call, with the independence tests now
on all reducts of the arguments. The offending call can
vary with the reduct.

For the hidden product test over arbitrary R-valid Γ
neither alternative can simply be ignored. The case of
a product is familiar from p G g p. And **one** call
of the second kind in an otherwise successful check is
already enough to test all of historical EP. In (72)
take A(X)=X. In the generic product body there is just
p (j w) (z e). The head j is a variable, so j w cannot
reduce to a product. The index and the input retain
their indicated locals. There is no third argument.
All other syntax in this generic body is normal. The
hidden product meets the response hypothesis of this
section. The failure construction of §61 uses exactly
this shape. The same argument at K X applies to every
generic reduct since only K can change. Conversely EP
gives handling in both cases by ordinary typing and
subject reduction. This sharpness is for the open
contexts of §61. It does not convert (80) into an
equivalence with EP.

### Checks

[The finite controls](../experiments/overnight-identity-r2/scope.py)
use ι. The first one takes

    D(z) = (λj:e.e) z           C(z) = p D(z) z
    h : Πz:e.Πr:e→e.r C(z)
    Πh:(Πz:e.Πr:e→e.r C(z)). h e l₂ (λd:e.h e l₁ e) .

The changed return C(e) is read at the introduction of
the unused d. The script checks the first product there
before and after, and all five reducts including the
start after supplying ι. The value uses z but its index
can discard z.

For a nested example take v:ΠL:e.L, r=p e e,

    Πz:e.τ(r,p ((λj:e.r) z) ((λj:e.v r) z)) .

The value can discard z. The index retains p in the
generic syntax. The open and specialized graphs have
4 and 234 terms respectively, all with R sort e. With
r=p e (e→e) the separate test τ(r,p r (v r)) has a
non-product generic index whose instance **does** reach
a product. Its 63 specialized terms also pass. Additional
tests cover duplication, a fresh full call after a partial
call, earlier variables in the index, the excluded double
dependence and two different sorts of the same assignment
in the non-functional table of §52.

To test 3 without (85) take g=λq:H.e and M=p G g p.
Then d(H₀ M)=e, whereas H₁(d M)=g ι. The first cannot
reduce to the second. This refutes that inequality without
its stated restriction. The example has R sort e after
specialization. No loss or counterexample to historical
EP is claimed.

## 71. Two ways to keep the exact return

Work now at the original p:H with i=ι. The two rules
below go beyond the no-product condition in §68. One
also permits a local variable in the index and in the
returned value. As in §68 they are tests on the written
subject for **all** stored proofs. They use no assumption
on historical EP.

In R-valid Δ=Γ,p:H take a proof of m:T. Select any
partial calls as in (82). At each selected full call
p D u use one of these rules.

1. D is normal and uses only variables of Δ. Replace
   the call by the projection of u.
2. Supply a fixed R judgment Γ,X:e ⊢R q:X and replace
   the call by q[Φ(D)/X], where Φ denotes this projection.
   Require the desired translation of u by (82) to reduce
   to q[Φ(D)/X]. One can use further selections in D.

In 1 no restriction is placed on u. In 2 the second input
can use locals through the index, with p already replaced
by i on the target side. Unselected syntax is projected
as before. The reduction requirement is on the original
expression at that position with its enclosing binders,
before transporting selections. When rule 2 discards u
there is no further proof obligation inside u beyond
that requirement. Since (82) already discards D, the
additional selections in D for rule 2 may be specified
separately. Thus the projection is below the desired
translation. In particular it converts to m[i/p].

**Theorem.** Φ(m) has an R typing with assignment Φ(V)
for V=T and some induced selections on T. Here an
induced selection of kind 2 need only have conversion
of the two outputs, including after any substitution for
locals. A literal assignment is preserved exactly. At
a further λ the assigned return itself can be used in
the induction on its prior sorting proof.

Use the proof of §69 with only its **first** answer.
Transport labels through reductions and local substitutions.
In 2 ignore changes in the value u and follow reductions
inside D. The replacement q has no local free variables
besides its slot X. Hence the projection respects every
such reduction and substitution. Agreement by conversion
at all the copies follows from the initial agreement.
In 1 the generic D still cannot change. In particular
substitution for a local cannot give it a new redex.

At p D u variable inversion forces the R assignment
of u in the application to reduce from D. Every old
assignment of the whole call also reduces from D.
In 1 **both are literally D**. Project the proof of u
and use the markings it supplies on D. In 2 project the
proof of D:e, available by inversion at p. Use exact
substitution in q:X. Carry the labels on D forward
to the old assignment of the call. Neither argument
requires identifying two markings of one expression.
At a lambda, project the old codomain sorting with the
markings returned by the body. At application join the
two projected domains and keep the projected return.
Partial calls use the proof of §69. This proves the claim.

If m merely handles T, the same proof gives a reply on
some further reduct of the desired translation. Follow
the generic reductions to the R response, carrying the
labels as in §68. In 1 it suffices now that D **reduces**
to a normal expression in Δ. Prepare those indices
inside out first. For any use of 2 take the indicated
projection at the start, before these reductions.
In particular if the value and index then reduce at
different speeds one need only follow the index. It
would be wrong to require an unchanged syntactic match
on all intermediate expressions.

### A consequence for a normal operator

Take a normal λp:H.m with R assignment H→e in Γ. Suppose
p never has a third argument in m. At every p D u ask for
one of the following, ignoring the discarded index in
the first case.

* D uses no locals. It can be a product and can contain p.
* D is a local variable X:e and u uses no other local.

Then (λp:H.m) i handles e. Invert and lower the
introduction return to e to get m:e. Apply 1 at the
first kind of site. For the second kind obtain rule 2 inside out.
The old proof gives u:X by variable inversion and
normality of X. Keep just Γ,p:H,X:e, removing the other
locals by c of §65. This preserves the subject u and
the assignment X. We may also move X before p since
both declarations are closed. Project u by the result
already proved, using the choices inside it. Equivalently
induct on the size of u. Treating X as an older variable
does not spoil the hypotheses at an inner call. The
result in Γ,X:e still has exact assignment X and can
be taken as q. Replacing at D=X gives the chosen
translation of u itself. Here the resulting projection
can be taken to be exactly the full (82) throughout.

Since the generic subject is normal and p has no third
argument, the full projected expression is normal. In
a variable spine other heads are unchanged. The bare
and partial uses of p give normal lambdas and the full
use returns the projected second argument with nothing
left on its application stack. Thus the R reply at e
is a normal form of the call. Confluence gives handling.

This removes the apparent obstruction of a normal product
index **as a return alone** in §70. For example p G g p
always admits the first erasure to g i with exact R sort
e for a closed normal g:G in R. The third argument is why
this observation gives no handling theorem about g i.

[The checks](../experiments/overnight-identity-r2/localpair.py)
combine the product index (e→e)→(e→e) with p X (v X)
under X:e and an older v:ΠL:e.L. They also give the
16 possible generic states of p M (v M), M=(λs:H.s e e) i.
Each current first input D gives v D:D exactly in R. If
the second copy of M has already become e and the first
has stayed M, the actual value v e cannot reduce to v M.
The projected value is obtained from the original v M.

## 72. A single pair of local variables

The next case is p X y with two locals X:e, y:X.
That one additional variable already tests the entire
historical question in an R-valid context. More precisely,
the **same** normal template tests three different
assertions depending on the inputs. Section 73 checks
the upper-class requirement of #137 separately.

Use Ω⁺ for the universal question or ★ separately.
Use H,G,ι of §1 and τ of (56). Put

    V = ΠX:e.X→(e→e)→e              a = λf:V.f
    F_p = λX:e.λy:X.λr:e→e.r τ(X,p X y)
    F₀  = λX:e.λy:X.λr:e→e.r τ(X,y)
    Q(F) = Πj:G.Πw:H.Πz:j w.Πr:e→e.Πk:V→V.k F (j w) z r .       (86)

All the displayed syntax is normal with p:H a variable.
F_p and F₀ have R type V and Q has R sort e at each.
The sole use of p is the indicated full application.
Take a closed normal g:G in R. Put M=g ι and take any
u:M in D in an R-valid Γ **handling** M. No handling
of M at e is assumed. With l₁,l₂ of (80) write

    c(r) = h g ι u r a                 m = λd:e.c(l₁) e
    b = c(l₂) m                        B(F) = Πh:Q(F).b
    D(g,u) = λp:H.B(F_p) .                                         (87)

Here the notation D(g,u) is local to (86)–(87). It has
the same inputs as the first family of (80). There is
one extra parameter k to ensure that the identity a
exposes **the same two local variables** whatever actual
inputs the hidden call will use.

### Pointwise result

D(g,u) has ordinary type G and handles G. It has that
R typing at the start if u already has a compatible R
assignment. Its application to ι reduces in three steps
to B(F₀). One contracts the outer lambda and the other
two are inside F. Put

    S(u)    λd:e.u handles e→M .                                  (88)

The call D(g,u) ι handles e **if and only if** S(u).

Here is the proof. Variable inversion at h bounds the
assignment of c(l₁) by a F M u l₁, allowing changes to
the arguments. For F=F_p or F₀, weak-head evaluation
takes five steps to its first product

    e→τ(M,p M u)              or              e→τ(M,u) .

The first step uses a, the next three use F, and the
last uses l₁. With l₂ the result instead takes a function
with the displayed product type and returns e. All later
product choices factor through the first one by
[C068](../research/claims/C068.md#which-product-is-relevant).

In the generic case M:e in R. Accept a compatible
assignment of u by lowering just the domain of p M.
The result still has type M. This sorts the first τ
at e. At h use the same domain join for z and keep the
return unchanged. Introduce m and then type b at e.
The ordinary proof uses just conversion. To handle
reductions join the two copies of u below the request
and choose a compatible answer. These copies are the
only possible changes in the generic operator. With
F₀ the same calculation succeeds if S(u) supplies
a sorted compatible assignment for the chosen u,
as in §67.

Conversely ask for the same reduction at both occurrences
of u in B(F₀). The neutral head h and all displayed
binders survive. Inverting a typed reply at m forces
an R-sorted assignment below τ(M,u′) for u′ below
the request. The lambda inside this τ forces an R-sorted
compatible assignment for a further u″. Use the comparison
with the domain at its k as in §67 and remove the extra
variables. This gives S(u). Ordinary typing at the literal
sort e holds on the requested product by ordinary subject
reduction, so neither historical ending would avoid this
requirement.

### Three scopes

* **R-valid contexts.** Universal handling at ι in
  (87) is equivalent to historical EP. It suffices
  to test a single variable v:W and u=v e, so even
  D(g,u) itself can be normal. Use the W,N,M of §55
  on failure. The input v e handles M by its R assignment
  N and normality. S(u) fails by the first product of W.
  The converse follows from EP and ordinary subject
  reduction. Even the generic hidden product Πp:H.B(F_p)
  is normal and R-sorted here.
* **Closed inputs.** For Γ empty this test is exactly J
  by §67, since (88) is the very same pointwise condition.
  In general u need not be normal.
* **Closed normal operators.** Use any normal R-valid Γ
  of §24 in the following specific form. Take a closed
  normal telescope Z, normal Z ⊢R E:e and closed normal
  compatible R inputs σ for Z. Put Y=ΠZ.E, Γ=v:Y and
  u=v σ. Bind v **by a product inside** the operator,
  giving λp:H.Πv:Y.B(F_p). Choose g as in §55 on the
  ordinary Eσ:e so that M=g ι ↠ Eσ. This is essential.
  We do not assume that Eσ has R sort e. The operator
  is closed normal of R type G. Its call on ι has exactly
  the three steps above, one available at each stage,
  then is normal. The first product and the next one
  have R sort e. For the intermediate call use I(M) u:M
  by lowering its input alone. In the last product
  the answer at e is equivalent to S(u), by inversion
  at v and the pointwise result. Every R assignment
  of the normal u reduces from Eσ. Conversely u has
  type Eσ by the domain joins. Hence S(u) is exactly
  existence of an R-sorted reduct of Eσ, using the mixed
  rules for the dummy lambda and strengthening past v.
  It follows by [C103](../research/claims/C103.md)
  that the test on just these operators is equivalent
  to Six. The empty telescope is allowed.

Consequently the unrestricted test on **all** closed
normal g:G in R where p never receives a third input
in the body is equivalent to Six as well. Here these
operators are lambdas by ordinary generation in the
empty context. Necessity uses the displayed family.
For sufficiency observe that the full projection in
§70 is normal when the input body is normal and there
is no third argument, even without any independence
condition. This is just the syntax argument of §71.
It is ordinarily of sort e. C103 gives the R sorting
of this normal form. No upper-class premise is used
in this equivalence.

## 73. Why that failure cannot witness the upper self-loop

For the operators in (87) there is a sharp difference
between a failure at ι and a witness at the vertex of
#137. We can test (88) with an argument known to be
**lower**. Thus an operator from this family that fails
on ι already fails a required test for being upper.
Recall [the two classes of C033](../research/claims/C033.md#2-two-classes-of-arguments).

Use the settings of §72. In a fresh extension by

    c : ΠX:e.(e→X)→X           put    f_c = λX:e.λy:X.c X (λd:e.y) .

This is a normal R typing f_c:H. The operator c here
is a fresh variable, distinct from the notation c(r)
in §72. The following are equivalent, weakening the
tester for the test at f_c.

1. S(u).
2. D(g,u) ι handles e.
3. D(g,u) f_c handles e.
4. D(g,u) is upper at G.
5. D(g,u) is lower at G.

The same equivalences hold for the closed normal version
with the additional Πv:Y of §72, reading S(u) under v.
They concern these particular testers, not all g:G.

### The lower input

In fact f_c accepts any list of **handled** arguments.
The proof works after all the permitted renamings of c.
For a first handled input T:e, work below the first contraction.
Under y:T type c T (λd:e.y) at T. After reductions
of T use a common further R:e response on all its
copies to do this. Thus the first application handles
T→T. At a second input n:T, reduce the expression
to c T (λd:e.n). For any request on n get a further
typing at a reduct U of T by handling. Ask for an R:e
response on T below U, lowering the assignment of n
to it. This introduces the unused binder. Thus
λd:e.n handles e→T. The variable head c can take
both arguments by domain joins. It remains neutral
and can take every further handled list by
[Spines.neutralStep](../formal/FrontierResearch/Spines.lean#L90-L108).
Changes of the chosen ordinary products and ending
types are harmless by product comparison and confluence.
With no arguments use normality. This proves lower
membership since upper inputs handle their types.

A Lean 4.33.1 stdin check `PairProbe.dummy` verified the
step from handling T:e and n:T to handling λd:e.n at
e→T, for arbitrary specifications with e:e and (e,e,e).
The axiom report was `propext`, `Quot.sound`. The full
class comparison is informal.

### Why the test is exact

The equivalence of 1 and 2 is §72. Lower implies upper.
Upper implies 3 by weakening into the fresh extension
and using the lower input just proved.

For 3 ⇒ 1 reduce the tester to the product with

    F = λX:e.λy:X.λr:e→e.r τ(X,c X (λd:e.y)) .

Make the same request on both occurrences of u. At the
variable h the five head steps of §72 now force an
assignment below

    τ(M,c M (λd:e.u′))

at the body of the introduction in b, for a further u′.
Inverting a sorting of any reduct of that τ reaches the
inner call of c. All its reducts retain both arguments.
The second requires an R typing of λd:e.u″ at an
assignment convertible to e→M by inversion on c.
This is S(u) after removing the extra declarations.
For c itself one can substitute λX:e.λk:e→X.k e
exactly. In the closed normal version keep v and
remove c by the same substitution weakened under v.

Finally assume 1. Test the operator against **any**
handled f:H after an allowed renaming. S(u) transports
along that renaming by lifting the requested reductions,
as in §62. If v is bound, first weaken into its
unchanged declaration. In the empty test use §72.
After supplying f there cannot be any more arguments
at the literal sort e.

After the outer contraction the variable call in Q
prevents evaluation of the displayed F as an operator.
Inside F, however, arbitrary reductions of f X y may
have occurred. In the generic context X:e,y:X, f X y
handles X by §51 on two variable inputs, since f
weakens there. Take a further t with exact R type X.
Thus the generic τ(X,t) has R sort e. Choose a common
answer u′ for both copies of u with assignment U
convertible to M and itself R-sorted, by S(u). We may
use U:e by isolation since M:e and U ≡ M.

The missing sorting is now

    τ(M, t[M/X,u′/y]) : e .

Apply [§59](#59-allowing-arbitrary-r-proofs-in-the-forward-test)
to the R proof of τ(X,t). The one pair X,y has inputs
M:e and u′:U with U:e. This meets even every written
mark, without pretending that u′ has exact assignment M.
We therefore have the indicated sorting in R. Use this
answer in both specializations of the declaration of h.
The same five head steps form m and then b. This works
below the original request on f X y and the independent
copies of u. All other written parts are fixed. This proves
handling and so lower membership. No classification of
arbitrary elements of H was needed.

### Controls and scope

[The controls](../experiments/overnight-identity-r2/localpair.py)
use g=λs:H.s e e. They check both five-step head paths,
including the first product. In the closed normal case
Y=Πj:G.Πw:H.j w and u=v g ι. The single-step alternatives
are checked at all four states, including the endpoint.
The open control uses v:(λd:e.e→e) e and u=v e.
The closed control with u=M has 64 states, including
16 below B(F₀). The fresh c gives the required stored
return with λd:e.u and all four states in that test
have R sort e. The examples show positive typings.
The implications in the event of loss are not examples
of loss.

This rules out using (87) itself as the upper g of
the C033 self-loop. It leaves open whether **other**
upper operators without a third argument can separate
ι from the lower inputs, and what happens when the
returned function is applied. Section 1 uses that
last possibility.

## 74. An exact return for every other input

[Section 73](#73-why-that-failure-cannot-witness-the-upper-self-loop)
left open whether an **upper** operator can distinguish ι
with no third argument. There is a way to make exactly this
test, conditional on the corresponding loss. The operator
in §75 uses p once. Its generic application is

    p (D T y) (k T y) .

The difference from §72 is that we first specialize D,k
but keep T,y bound in an inferred lambda. This lets us
recover the **expanded** assignment before using the actual
arguments. The recovery works for every handled q:H
outside the conversion class of ι. For ι it would fail on the adverse data in §76.
Section 76 gives the precise equivalences. In particular
the closed normal upper test here has exactly the strength
of Six. No failure of Six or historical EP is known.

### A consequence of the path in §59

In any PTS, suppose x has declaration a **variable** X.
Use the path from [§8](#8-can-the-assignment-escape-from-the-argument),
following the body of each lambda and the operator of each
application. If it ends at this free x and m:U in R, then
for some telescope Z, possibly empty,

    U = ΠZ.X                  m ↠ λZ.x .                          (89)

Both variables weaken under Z. Even the domains on the right
can be chosen identical to those in U. At x use lookup.
Assignment reduction of the product changes only its domains,
so perform the same changes on the lambda. Introduction adds
one matching domain. Application to b removes one, substituting
b into all later domains on both sides. This proves (89)
by typing inversion and induction on the path. A targeted
Lean 4.33.1 stdin test proved this matching of domains and
the consequence `Tail74.terminal` for U=X, with axiom report
`propext`, `Quot.sound`. It used
[Pair](../formal/FrontierResearch/Pair.lean#L11-L52)
and introduction inversion. There was no assumption on
normalization or functionality.

### Apply the path test before specialization

Use H,G,ι of §1, e:e and the mixed rules (s,e,e), (e,s,e).
Take an R-valid Δ and any ordinary q:H handling H there,
with q not convertible to ι. In Δ,X:e,x:X, every request on
q X x has a further t with R type exactly X, by the
[neutral input argument](#proof-for-the-two-application-tests)
twice. No such t has a path to x. Otherwise (89) gives
q X x ↠ x. This implies q ↠ ι by
[IHeadExact.literal](../supplements/identity-head/IHeadExact.lean#L36-L49).
In brief, invert the two applications on fresh variables.
The reductions must expose two lambdas of q since a
non-application is reached each time. Substituting a fresh
variable cancels the weakening. The resulting body is the
second variable and ordinary generation gives domains
reducing to e and the first variable.

Now in any R-valid extension of Δ substitute A for X
and n for x. Assume R proofs of

    A:e            n:B            B:e              A ≡ B .

Using [§59, (67)](#59-allowing-arbitrary-r-proofs-in-the-forward-test)
gives

    t[A/X,n/x] : A in R .                                        (90)

Indeed every mark is covered, even a written mark, by the
sorting B:e. The root is off the exceptional path, so we
get the exact A. In particular t may still use x inside
its arguments and stored sorting proofs. Taking t=x instead
would give only B by this argument. One cannot in general
go back up from B to A.

For any **lower** q at a legal type convertible to H in
an R-valid context, either this proof applies or historical
EP already holds in the specification. Convert the ordinary
type to H, preserving membership by the allowed product
and ending choices in C033. Lower implies handling. If q ≡ ι
then q ↠ ι and the
[original lower test](../supplements/identity-head/IHeadOriginal.lean#L59-L78)
gives EP. See the [identity head proof](2026-12-14-identity-head.md).
The broader classification by projections is also in the
[Route A draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/0bf8e123546fbcb4948093005641b4133a40ba58/notes/route-a-predicate-loss.md#which-inputs-can-break-an-upper-predicate).
Here we need (90) on an **unsupplied** response. Lower
membership of q alone does not promise it at an arbitrary
chosen A.

## 75. Retain the lambda in the first product

Use exactly the data of [§72](#72-a-single-pair-of-local-variables).
Let g:G be closed normal in R, M=g ι. In an R-valid Γ
take an ordinary u:M which handles M. There is no handling
hypothesis on M at e. Use fresh binders. We repeat the
predicate of §55 with local names

    τ(A,n) = Πl:((e→A)→e).l (λd:e.n)
    Z = T:e,y:T            K = ΠZ.e
    P = λZ.τ(T,y)          Y = ΠZ.τ(T,y) .

Here P:K and Y:e in R. For D:K use

    L(D) = ΠZ.D T y
    V = ΠD:K.Πk:L(D).(L(D)→e)→e               a = λc:V.c
    F_p = λD:K.λk:L(D).λb:L(D)→e.
            b (λZ.p (D T y) (k T y)) .                          (91)

Put F₀ for the same expression with k T y replacing
p (D T y) (k T y). Write l₁=λs:e.e→s, l₂=λs:e.(e→s)→e.
With F a term of type V define

    Q(F) = Πj:G.Πw:H.Πz:j w.ΠD:K.Πk:L(D).Πr:e→e.Πc:V→V.
           c F D k (λb:L(D).r τ(D (j w) z, b (j w) z))
    C(r) = h g ι u P v r a
    m = λd:e.C(l₁) e                     n = C(l₂) m
    B(F) = Πv:Y.Πh:Q(F).n                 A(g,u) = λp:H.B(F_p) .  (92)

No p is written in n, g or u. Both Q(F_p) and Q(F₀)
are normal. The hidden assignment in (92) is the only
reason for introducing v. In R, v has type Y, a proper
reduct of L(P). In particular it can be supplied as k
by reducing the domain in the assignment of h.

**Theorem.** A(g,u) has ordinary type G and is upper at G.
It has that initial R typing if u has an R assignment
convertible to M. For any ordinary q:H that handles H in
the same context,

    A(g,u) q handles e    iff    q ≢ ι  or  S(u) ,                (93)

where S(u) means that λd:e.u handles e→M as in (88).
Thus a lost call on ι can coexist with upper membership.
Statements about such loss below are conditional.

### The two heads

First consider (91) and its erasure. Both have R type V,
using the exact inputs under Z. The same is true at the
two intermediate bodies ι (D T y) (k T y) and
I(D T y) (k T y), where I(A)=λb:A.b. All four corresponding
Q have R sort e. At b (j w) z the assigned type D (j w) z
has R sort e, so the lambda inside τ can be formed.
Then introduce on b and apply c. The variable c keeps
the whole calculation blocked in the written expression.

Let W be the inner λZ of F after specializing D,k to P,v.
Define

    R(W,u) = τ(P M u, W M u) .

The first product in the assignment at C(l₁) is

    e → R(W,u) .

At C(l₂) it is (e→R(W,u))→e. Both weak-head paths have
six contractions. Start with the assignment
a F P v (λb:L(P).r τ(P M u,b M u)), with r already
replaced by l₁ or l₂. Use a, three lambdas of F, the
continuation and lᵢ. The application W M u is **still
present**. Every product obtained by reducing that assignment
further factors through this first product by
[C068](../research/claims/C068.md#which-product-is-relevant).
Inversion at h also bounds the assignment before this step.
Its seven inputs consume seven displayed products of Q.
Reducing under these products before consuming them can
only lower the instantiated result.

Suppose u has a compatible R assignment. For F_p we
have W:L(P) in R. Under T,y reduce only the input of
p (P T y) to τ(T,y) and keep P T y as return. Its
sorting in R is immediate by application of P. The
two intermediate bodies with ι work the same way.
Hence W M u:P M u, reducing the last input domain to
a join as needed. P M u:e by the same join. Consequently
R(W,u):e in R. Use the two products just computed to
introduce m at e→R(W,u) and apply C(l₂). Close the
products and the outer lambda. This proves the initial
assertion and the two intermediate typings. Ordinary
conversion gives the initial D proof from ordinary u:M
alone. For the empty handling test on the operator join
requests on the two copies of u and take a compatible R
reply by handling. There are no other reductions there.

### Erasure

The call on ι reduces to B(F₀). Now W₀=λT:e.λy:T.v T y
has R type Y. Thus W₀ M u has assignment τ(M,u)
when u has a compatible R assignment. Moreover

    every R assignment of every reduct of W₀ M u
    reduces from τ(M,u) .                                       (94)

With both root applications retained, invert the lambdas.
The generic body v T y has every assignment below τ(T,y)
by lookup and application. Follow the product reductions
and instantiate the arguments, including any reductions
inside them. With only the outer application left the
operator has form λy:M′.v M″ y for reducts M′,M″ of M.
Apply the same inversion to this single lambda. With
both steps taken use lookup at v directly. No head of
v can disappear. This covers all reducts and arbitrary
assignment reductions, even when M or u never normalizes.

Request an arbitrary reduct of u at both copies in B(F₀).
Invert an R-sorted reply at the lambda m. By the first
product for C(l₁), its formation sorts a reduct of
R(W₀,u′) for u′ below the request. The outer τ keeps
a lambda whose body reduces from W₀ M u′. Inverting its
introduction and using (94) gives an R-sorted reduct
of τ(M,u′). Inside this second τ the application of l
forces an R typing of λd:e.u″ at an assignment convertible
to e→M for some further u″. Remove extra declarations by
[Thin.drop](../formal/FrontierResearch/Thin.lean#L118-L131)
on this lambda, or substitute the closed images of §65
in prefix order. This proves S(u).

Conversely if S(u) holds, synchronize requests on the two
copies of u. Get a common u′ with a sorted compatible
assignment by [§67](#67-what-the-two-closed-identity-tests-decide).
Thus τ(M,u′) has R sort e. Use this assignment on W₀ M u′
in the outer τ. It agrees with P M u′ by conversion, so
join the two domains at l. This sorts R(W₀,u′) and
reconstructs the response at B(F₀). Since handling is
invariant under conversion this settles (93) for q ≡ ι.

### All other inputs

Take q as in (93) with q ≢ ι. After the outer contraction,
reductions independent of u occur just inside

    q (D T y) (k T y) .

Here D,k,T,y are the **formal variables** of (91).
This term is an instance of q X x by the two normal
neutral images D T y and k T y. Every contraction lifts
to the generic call. Neither image has internal steps or
can create a beta redex at a boundary. This continues
under binders and through copying or erasing images.
Apply §74 to the lifted request. In F take the further
body t[D T y/X,k T y/x] given there. It has exact R type
D T y by ordinary exact R substitution. The resulting F
has R type V and Q(F):e as before.

For the **inferred** W, use (90) on the same t with

    A = P T y           n = v T y            B = τ(T,y) .

Both sortings are available under the still generic
T,y. We obtain the exact P T y. Thus W:L(P) and the
calculation for F_p gives an R reply after synchronizing
and repairing u. We never needed to sort τ(M,u′) here.
This proves (93).

To see upper membership, work after any permitted map
to an R-valid context. The hypotheses persist, lifting
requests on renamed syntax to the original positions.
A nonempty lower list for G has just one input at a type
convertible to H. By §74 either (90) applies to the generic response
or EP gives the required handling by ordinary subject
reduction. Convertible ending types use confluence.
This proves the theorem.

## 76. Three scopes of the upper test

Take Ω⁺ for universal historical EP, or ★ for EP in ★.
Use (91)–(92), allowing only u with an initial R assignment
convertible to M in addition to the handling hypothesis.
The following are exact equivalences for the assertion
that **every** indicated A(g,u) ι handles e.

| Operators tested | Equivalent assertion |
| --- | --- |
| Normal, in arbitrary R-valid Γ | Historical EP |
| Closed, with no normality requirement on u | J of §63 |
| Closed normal, including the extra product below | Six of C103 |

In the last row allow both closed normal (92) and

    λp:H.Πs:R.B(F_p)                                             (95)

with R a closed normal R-sorted type and normal u in s:R.
Here R in the binder denotes a type, distinct from the
typing relation. The upper proof goes through under s
by weakening q. In (93) read S(u) in this extension.
Since the declaration is normal, only the body can
reduce after exposing this product. A loss under s
prevents a sorting of the product, and an R:e body
answer gives an R:e product answer by the mixed rules.

For each failure obtained in Γ, take the single upper
entry (Γ,A(g,u),G) in addition to the lower entries.
By [EdgeExact](../supplements/identity-edge/EdgeExact.lean)
this proves a C033 self-edge at (Γ,ι,H) on adding
(Γ,ι,H). Use (95) as this entry in the third row.
The last **two** rows give empty-context witnesses on
their respective failures. The argument list **for ι**
is G, the operator, ι, of length three. Inside the
operator p only has **two** arguments. These counts
address different questions.

### Proof

The first row follows from (93) with v:W, u=v e
as in §55. The term u is normal and has an R assignment
N convertible to M. On failure N has no R-typed reduct.
The first product of W forces every assignment of v e
to reduce from N, ruling out S(u). Conversely EP
gives handling. The second row follows from (93) and
[§67](#67-what-the-two-closed-identity-tests-decide),
which uses exactly the same quantifier on g,u and
the same S(u). In either row, if S(u) fails we can
first ask a failed request on u and continue to a
compatible R assignment by handling. No further input
can then have a sorted compatible assignment.

For the third row use a normal telescope Δ, normal
Δ ⊢R E:e and a compatible closed normal supply σ as in
[C103](../research/claims/C103.md#the-equivalences).
Take R=ΠΔ.E, u=s σ in (95). Put

    J₀ = ΠΔ.e           t = λf:J₀.f σ             b = λΔ.E
    g = λj:H.j (J₀→e) t b .

The three displayed terms t,b,g are closed normal.
In R they have types J₀→e, J₀, G, respectively, by
joining the individual domains as in §1. This works
also for empty Δ. Now M ↠ Eσ and u has R assignment
Eσ. All its R assignments reduce from Eσ by variable
inversion along the spine, since R already displays
its products. Thus S(u) is equivalent to existence
of an R-sorted reduct of Eσ. Forwards remove the
unused s after sorting such a reduct. Backwards
lower the assignment of u to it and introduce the
dummy lambda. This tests precisely Six. Conversely
Six gives success on the entire third row by ordinary
reduction at the literal sort e and C103 for the
closed normal endpoint. By §72 this last implication
even applies to **all** closed normal R operators at
G without a third argument to p. Requiring the upper
class as well leaves this equivalence unchanged.

### The site of §7 and the limits

In the first and third failure constructions u is
normal. There are exactly three steps from the call
on ι to the normal product ending in B(F₀), with a
unique redex each time. The call and both intermediate
terms have R sort e by §75. The last step contracts
the call of I(D T y) **inside the declaration of h**.
Before and after it, that declaration has R sort e.
Yet in the proposed failure every attempted introduction
at m after the step would sort a reduct of τ(M,u).
That would give S(u). The same reasoning excludes all
R-sorted future products in the second row for the
failed request chosen above. In every case ordinary
typing at e follows by subject reduction from the
typed call. Both historical endings require R sort e
at the failed subject, since e has no proper reduct.
The reversed printed rule remains separate.

[The controls](../experiments/overnight-identity-r2/hiddenpair.py)
check both first products at all four generic bodies,
each after six head steps. They compare the literal
assignment Y with the expanded L(P) and check the
exact P T y for the nonidentity input of §73. The non-functional
table allows both output sorts at the stored τ(T,y)
under the dummy binder. At the occurrence inside P
one must still choose e in this proof. Choosing the
other sort at both occurrences failed the input check
on that example. The script checks 4, 64 and 4 raw
states in the open, closed and closed normal examples
and 4 for the nonidentity. They are positive controls.
None asserts failure or exhausts all R proofs.

The third row has a finite upper proof if supplied
with a bad instance of Six. It does not show that
failure of historical EP forces such an instance.
A sharper question is whether the same technique can
take an **arbitrary closed** loss from §1 to a failure
of J. That requires a closed handled u with no sorted
assignment on any further reduct. The unsorted return
at v:W in the first row alone does not provide such
a term. Closing v with c(W) of §65 keeps W in the written
term. Even c(W) e cannot handle in this case. Reduce W
to e→N inside c(W). Every possible response retains
that arrow up to reduction and must sort its return.

## 77. One more argument inside the assignment

The upper test can use **just p X x at two fresh variables**,
the very call of §72. We need no retained lambda around
that result in the supplied term. Instead, one application
in an *inferred type* changes what a lower input can see.
We compare two operators. They use the same F, the same
actual arguments, the same m,n and the same context.

Use Ω⁺ or ★. Keep K,P,Y,L,τ,l₁,l₂ from §75. Let g:G
be closed normal in R. In an R-valid context use either
U(t)=t or U(t)=α t with a variable α:e→e. Put A=U(g ι).
Take ordinary u:A handling A, and use S for

    λd:e.u handles e→A .

As before this asks for a sorted compatible assignment
after every request on u. In either case a compatible
R-sorted assignment can use sort e by isolation.
For the tagged case U(t)=α t this also follows directly
by joining at α and using ordinary reduction and generation.

Replace V,a,F in (91) by

    V = ΠX:e.Πx:X.(X→e)→e        a = λc:V.c
    F_p = λX:e.λx:X.λl:X→e.l (p X x) .                           (96)

Write F[t] for the same three lambdas with body l t,
where t can use X and x. Put R=j w and T=U(R) under
j:G,w:H. Use two choices for the last line of Q(F).

    Qᵢ(F) = Πj:G.Πw:H.Πz:T.ΠD:K.Πk:L(D).Πr:e→e.Πc:V→V.
             c F Xᵢ xᵢ (λb:Xᵢ.r τ(Zᵢ,mᵢ))

             Xᵢ               xᵢ       Zᵢ         mᵢ
    i=0      T                z        T          b
    i=1      Πy:T.D T y       k T      D T z      b z             (97)

Keep C(r)=h g ι u P v r a, m=λd:e.C(l₁) e and n=C(l₂) m.
Use Bᵢ(F)=Πv:Y.Πh:Qᵢ(F).n and Aᵢ=λp:H.Bᵢ(F_p).
Index 0 uses
the output of the call directly. Index 1 applies the
output to one more argument, **only in the assignment**.

**Theorem.** Both operators have ordinary type G and handle
G. They have R type G initially when u has an R assignment
compatible with A.

* Both calls on ι handle e exactly when S holds.
* A₀ is upper iff it is lower iff S holds.
* A₁ is always upper. It is lower iff S holds. For every
  handled ordinary q:H in this context, A₁ q handles e
  iff q ≢ ι or S holds.

The same conclusions apply on closing a normal R-valid
telescope by products inside the operators as in (95),
with S under the telescope. In that case read the final
pointwise test on q in the earlier context. To test lower
versus upper one still takes all permitted futures.

### The computed assignments

All domains of (97) are normal. In each row xᵢ has
exactly the indicated type, and mᵢ:Zᵢ, Zᵢ:e in R.
Thus each Q has R sort e when F has R type V, by
formation, introduction and application. At h use the
domain joins of §75 including L(P) ↠ Y for v. For F[t]
the six head contractions of §75 still work. This time
the first products are e→Rᵢ(t) and (e→Rᵢ(t))→e where

    D₁ = Πy:A.P A y            D₀ = Πy:A.τ(A,y)
    R₀(t) = τ(A, t[A/X,u/x])
    R₁(t) = τ(P A u, (t[D₁/X,v A/x]) u) .                        (98)

Use fresh names for the variable v and the formal binders
of t. As in §75 these are bounds on **all** possible
R assignments at the applications to h. In particular
an R-sorted reply sorts some reduct of Rᵢ(t) at the
introduction of m, using the then current copy of u.
Conversely sorting Rᵢ(t) at e gives the two products
needed for m,n when u has a compatible R assignment
and F[t]:V in R.

For t=p X x or either t=ι X x or t=I(X) x, both
specialized t in (98) get their exact first inputs
as assignments. Indeed A,D₁ have R sort e. The variable
v applied to A has type D₀, with D₀:e in R and D₁ ↠ D₀.
Reduce only the input of the relevant identity or p.
This sorts both returns. At i=1 use one further domain
join for u to get P A u exactly. As in §75 synchronize
the u requests for the empty test. This proves the
initial assertions and leaves only t=x on the ι path.

At t=x row 0 needs τ(A,u). Row 1 needs

    τ(P A u, v A u) .

The term v A u has R assignment τ(A,u) given a compatible
R assignment for u. Every assignment of any reduct of
v A u reduces from τ(A,u) by direct variable inversion.
Thus in *either* row the necessity proof of §75 recovers
S, by requesting the same u reduction twice. Its converse
types both rows using τ(A,u′):e for the chosen response.
In particular the outer product used to close v is
unchanged. Normal input data give the same three steps
to a normal endpoint, including the contraction in h's
declaration. As before a failed request has D sort e and
neither permitted historical ending could meet it.

### How lower inputs distinguish the rows

Take a handled q:H. Generic requests inside F[q X x]
are on q X x itself. Get a further t:X in R by §74.
This gives F[t]:V. In row 0, S supplies a compatible
assignment sorted at e after synchronizing u. Apply
(67) to the R proof of τ(X,t) to sort R₀(t) exactly
at e for that reply. Thus S suffices even for lower
membership. Conversely use the lower f_c of §73.
The forced R₀ at t=c X (λd:e.x) contains
c A (λd:e.u), giving S as in that section.

In row 1, for q ≢ ι use (90) with D₁ in place
of X and v A:D₀ in place of x. Obtain exactly D₁
regardless of S. Take a common handling response to
both copies of u. The extra application now gives
P A u′, sorted at e, so we can form R₁(t) at e.
With q ≡ ι use the previous result at t=x. For a
lower argument equivalent to ι, EP applies by §74.
This proves upper membership. For lower membership,
S suffices by the same proof and the case q ≡ ι.
It is necessary since ι is upper by the two-input
calculation of §1. All the positive arguments work
under the permitted renamings. S transports by
lifting requests and mapping replies. When closing
a telescope, weaken into the unchanged normal binders
and use the same proof. In the f_c test weaken c into
these binders as well, removing it afterwards by the
closed substitution of §73.

Thus all three equivalences of §76 use only the one
written pair X,x in (96), using row 1 with U(t)=t.
We make no minimality claim about other continuations.
For example §75 retained a whole lambda that could
receive further arguments. Merely counting literal
applications at p in the subject loses this information.

## 78. Reading both tests on the same arguments

We can say exactly what each row detects on the data
of a failure. In particular there is a closed analogue
of [§60's proof test](#60-a-universal-test-using-fresh-variable-heads)
if J fails, with a normal operator if Six fails.

In any R-valid Δ take arbitrary ordinary q:H handling H.
In Δ,X:e,x:X put E(q)=τ(X,q X x). Say that q passes
the following condition.

    For every reduct of E(q) some further reduct has
    an R proof at e with no mark on x in §59.                    (99)

That is, no lambda with immediate body the free x is
visited, including in any stored formation subtree.
This is an existence statement about entire proofs
after each request. A mark in one unsuccessful choice
of a proof cannot disprove it.

**Conditional theorem.** In each of the following cases
one pair of operators (97) can be chosen independently of
Δ and q. Weaken as necessary.

| Assumed failure | Where the two operators live |
| --- | --- |
| Historical EP | Normal in two extra declarations α,v′ after Δ |
| J | Closed, with α,v′ bound by products inside the operators |
| Six | Closed normal, with the same two product binders |

For the open version test q from Δ, weakened over the
two declarations. In all three cases

    A₀ q handles e       iff    (99)
    A₁ q handles e       iff    q ≢ ι .                           (100)

So this version separates a question about all the
stored assignments from the question about just the
outer path. These are implications from the failures
in the first column. There is no assumption that any
such failure exists.

### Common requirements on the data

Take a closed N with ordinary sort e and **no R-sorted
reduct**. Require closed normal g:G in R with g ι ↠ N.
Let α:e→e, v′:W(α) be the two fresh declarations of
R sort e. Use U(t)=α t, A=α (g ι), u=v′ σ for a list
of closed arguments. Require u to handle A and have
R assignment α N. Finally require, also under further
binders,

    all R assignments of all reducts of u
    reduce from α N .                                           (101)

S is false since even sorting such an assignment forces
an R typing of a reduct of N at a reduct of e. Remove
any extra variables by strengthening on the closed
reduct. The same reasoning forbids an R typing of a
lambda with immediate body any reduct of u. Equation
(101) matters because u can be nonnormal.

Here are the data for the three rows.

1. For historical failure use §60 with one pair.
   W(α)=(λh:D.e→α c) a exposes e→α N with N=c[a/h].
   Use σ consisting of e. The first product gives (101).
   This W need not handle its own sort, so we keep the
   context open.
2. For failure of J take the closed g₀,u₀ from the second
   row of §76 after the failed request. Write M₀=g₀ ι.
   The closed u₀ handles M₀, has a compatible R assignment,
   and no reduct has a sorted compatible assignment.
   Set

       N = τ(M₀,u₀)
       W(α) = Πj:G.Πw:H.Πz:j w.α τ(j w,z)
       σ = g₀, ι, u₀ .

   Ordinary conversion sorts N at e. No reduct has an R
   sort, by inversion at the inner dummy lambda as in
   §67. W is normal of R sort e. The neutral v′ supplies
   (101) by application inversion, and the list gives
   handling by domain joins at every request. Use (47)
   on N as in §55 for g. This choice keeps every redex
   of u₀ available to the person making a request.

3. For failure of Six take the closed supply data of §76
   with Eσ having no R-sorted reduct. Use those same
   g,σ and take N=Eσ, W(α)=ΠZ.α E where Z is the
   telescope of the supply. Again direct inversion gives
   (101), and now the actuals are normal too. A failing
   supply cannot be empty because Z ⊢R E:e.

All uses of a failed historical test here have the scope
of §76. The third case does not need the second construction.

### Proof of (100)

Row 1 follows at once from §77. In row 0 suppose (99).
A request on the generic q X x is also a request in
E(q). Its answer has the form τ(X,t), since neither
of the two generic binders nor the head of the application
can change. Inverting gives t:X in R by lowering to X
and dropping the extra variables. This supplies F[t]:V.
Use the unmarked proof itself in §59 with X assigned
A and x supplied by a common R-typed reply u′ to
both written copies. It gives τ(A,t[A/X,u′/x]):e
in R, exactly the needed R₀ of (98). This handles
the call.

Conversely every request on E(q) has form τ(X,t)
for q X x ↠ t. Make the same generic request inside
the written F after the outer contraction of A₀ q.
Inverting a response as in §77 sorts some reduct of
τ(A,t′[A/X,u′/x]) with t ↠ t′ and u ↠ u′. First
remove the h,v and unused dummy binders, keeping α,v′.
It is essential here that M=g ι was introduced *in
the assignment*. We have not requested an arbitrary
reduction in A and do not need it to handle e.

Apply the projection of §60 with the following minor
change. The image of X is any α L with M ↠ L. The
image of x is v′ with its **entire** list of arguments,
allowing each to reduce independently. Treat each such
image as a single variable when decoding. An earlier
prefix ending before this fixed arity cannot itself
represent a generic expression. The two heads are fresh
and distinct. Decoding is unique even when representatives
of one variable have become different on different
branches. Both images stay variable-headed, so actual
reductions either change a representative or project to
a generic step.

At the image of X, inversion gives just e. At the image
of x, (101) gives an image α L of X since M ↠ N.
Project the remaining local R proof as in (69).
Matching domains still match by uniqueness of decoding.
Introduction uses the projected sorting of its own
codomain. It cannot introduce a mark in this induction,
even in a store, since the corresponding actual body
would be a reduct of u. We have recovered an unmarked
R proof of a reduct of τ(X,t). The resulting sort is e
by its ordinary typing and isolation. This proves (99).
The argument also works after opening the two product
binders since their declarations are normal whenever
we close them.

### Distinct cases, including closed q

Condition (99) excludes ι by the written lambda with
body x at τ(X,x). But it also excludes the f_c of
§73 because a written λd:e.x persists after the two
generic steps. A fresh variable q:H passes by lookup
and application.

Even for closed inputs there are representatives of
these three behaviors. Use c(B) of §65, with the closed
O at ΠL:e.L. For a closed normal B of R sort e, every
reduct of c(B) has R type B and none becomes a lambda.
Thus c(H) passes (99). At every generic reduct use the
closed operator proof weakened under X,x. The argument
x has a lookup proof, the dummy body is an application
and its stored return is X. For the second case put
c(ΠX:e.(e→X)→X) in place of the variable c in f_c.
It stays neutral, so the same written mark persists.
All reductions of this closed f_c are typed at H by
the same calculation, and it cannot reduce to ι.
None of these facts about (99) assumes a negative
answer. The use of (100) to observe different handling
outcomes does require it.

The closed marked input is lower too. Repeat §73 with
the neutral closed c(B) in place of the variable, using
its exact R type at every reduct. So in the last two
rows of the theorem a **closed lower** argument already
detects failure at A₀, whereas every lower argument
passes at A₁.

[The paired checks](../experiments/overnight-identity-r2/onehidden.py)
use the same (96) in both rows on ι and the open f_c.
Each of the four tests has four states on each normal
subject and 64 in a closed case with a delayed argument.
They check both six-step paths for all four bodies
on the identity path including the generic body, and
for the marked body. In the example D₀ has sixteen
reducts, none equal to D₁. The marked output of the
generic calculation has exactly D₁. A separate small
check decodes twelve states with independent changes
to the tagged terms. All examples admit positive R
typings. They do not check the universal quantifiers.

**Remaining obstacle.** In the second construction the
entire u₀ must still be handled. Generating the product
for its type by a finite composition as in §64 allows
only prescribed head steps before the return, whereas
a general lost request from §1 can change a lambda
body before that lambda is passed on as data. A guard
at the function position can change the exact
assignment, as (98) demonstrates. The paired tests
make this distinction explicit. They do not yet let
one move such a request back into a joint template.

## 79. Descent through hidden products

**Question.** Could a failed request in §7 keep passing to
another one just by exposing more products of declarations?
Here is an obstruction for arbitrary tables. It uses no bound
on the number of products, head steps, binders, or uses of an
argument. The relevant step is the one in a
[C081 plan](../research/claims/C081.md). A plan must sort the
written subject. At each introduction λx:A.b it uses an
ordinary sorting of the assigned type B of b, recording B
at that sort as a further request. It can reduce assignments.
It cannot reduce subjects.

Here and below, expose products by weak-head reduction only.
Take the first Π, instantiate its codomain at the **written**
argument and repeat as necessary. Take no step after the
last instantiation. I call this the first return. For a variable
alone it is its declaration. All assignments by plans to a
variable spine reduce from its first return. Indeed each
product used by a plan reduces from the first exposed product,
by [factorization](../formal/FrontierResearch/TwinStream.lean#L41-L49).
Project the codomain reduction and substitute the unchanged
argument. Ordinary typing guarantees that each required
product is reachable. Use ordinary generation, product
injectivity for conversion, confluence and head standardization
as in [C068](../research/claims/C068.md#which-product-is-relevant).
In particular this is true on the *open* spine, whenever it is
ordinarily typable there.

### Recording where a return came from

Start with one finite ordinary context and one ordinarily
typable term. Take all occurrences in its declarations in
order, then all occurrences in the term. Number children
before their parent, putting a binder domain before the
whole body. The declaration of every variable occurrence
has a smaller number, even under further binders. Every
occurrence has some ordinary typing in its own original
scope by generation and context validity. This initial
syntax is the source.

Represent an expression by a closure (s,ρ). Here s is a
source occurrence. For each variable in its original scope
keep either a supplied closure or a variable still in scope.
The latter must have **exactly** its original declaration
instantiated at the preceding entries of ρ. Different fresh
copies are allowed. Additional intervening declarations are
allowed. Supplied closures already refer to the ambient
context, so substitutions are simultaneous. They need only
be finite trees, possibly shared. Read the result literally
with capture avoided. Weakening and fresh names cost nothing.

Let i be the number of s. Use vectors of naturals indexed by
the finite source, compared lexicographically from the *largest*
index down. Write εᵢ for the ith unit vector. Put

    w(s,ρ) = max({0} ∪ {w(a) | a supplied in ρ}) + εᵢ .         (102)

Use ordinary componentwise addition. Include unused supplied
entries too. Every child with the inherited environment has
smaller weight, extending under a binder by a fresh variable.
Every supplied entry itself has smaller weight.

**Assembly bound.** Any finite closure made from source
positions strictly before i with the old supplied entries
as intact leaves has weight less than (102). Indeed on
each branch the sum of new units has zero entries at i
and above. Compare first on those coordinates with the
maximum in (102), then use the extra unit at i. Taking
the largest of finitely many branches preserves the bound.
There is no uniform size bound on this new tree.

### Jump at a variable spine

Select a variable spine in the expression. Follow the
recorded representation down to its root, entering an
image when the **whole** selected occurrence is inside
that image. Suppose the applications down to its head
and the head variable itself are written in the resulting
code, with that variable still a variable at its declaration.
Arguments may contain any supplied entries.

**The first return has a representation of strictly
smaller weight than the starting expression.** Perform
the exposure on the original open spine. All its required
products already exist there. A head step remains a head
step under substitution, and its final Π stays a Π.
Instantiation commutes with the closing substitution.
Thus this gives the literal first return on the actual
spine, including all redexes left inside the product.

For the size claim work with the original declaration
and the original arguments. They all precede the spine.
To compute a head step, push the pending arguments as
closures, open a written lambda in its own environment
with its parameter supplied by the next argument, and
follow a supplied entry on lookup. To project a product
do the same opening on the codomain. These operations
read back as the indicated head contractions and
instantiations. In the open computation the initial
parameters are variables. Fill their slots only at the
end. Consequently all new code positions are earlier
and no old supplied entry has to be opened. This is
exactly the assembly bound. A bare substituted variable
can first be followed to its actual variable occurrence.

In particular any spine referring to a binder **inside
the expression** qualifies when the binder and spine are
in a single piece of code. A fresh binder cannot be
captured by an image supplied to that piece. The same
argument covers earlier declarations, even with arguments
using the most recent local variable. It does not assume
that the declaration is a visible product.

**Example excluded.** In ★ put

    B(W,L) = Πv:W.Πk:((e→L)→e). k (λd:e.v e).

There is no sequence of closed Wⱼ,Lⱼ with the initial
B(W₀,L₀) ordinarily sorted and

    Wⱼ ⇀* Πz:e.Cⱼ,    Cⱼ[e/z] = B(Wⱼ₊₁,Lⱼ₊₁)                (103)

for every j. The written Lⱼ need not be the first return.
In the next frame v is bound locally and the entire route
from that binder to the head v is written in its code.
If the frame itself is an image, enter it first.
A substituted piece strictly inside the frame cannot
contain this bound v. Jump at v e. Equation (103) would
give infinite strict descent in a fixed finite
lexicographic order. More generally the rest of the
frame is irrelevant, provided the initial term is
ordinarily typable and each selected spine refers to
a binder inside its frame.

If the equality only requires Cⱼ[e/z] to **reduce** to
the next frame, the lookup example of [§4](#4-examples-and-attempts-to-falsify-the-test)
does this indefinitely. Use Wⱼ=e→Tⱼ and Lⱼ=Tⱼ with the
next index of the [Barthe–Coquand construction](../research/claims/C018.md#a-loop-with-a-visible-identity).
The first return is Tⱼ. Opening the next frame requires
extra contractions there. So arbitrary reduction after a
jump would invalidate the descent.

## 80. Which plans must leave that descent?

This gives a necessary condition on failure, even with
nonnormal requests. We need the exact body of an introduction,
which may itself contain lambdas or redexes.

### A first assignment

Follow the path in [§8](#8-can-the-assignment-escape-from-the-argument).
At a variable start with its declaration. At a sort or
product start with its assigned sort. On the way back out,
a lambda puts a Π around the result with the written domain.
At application expose the first product of the result and
instantiate its codomain at the written argument. Denote
the result by P(b). The terminal sort, when needed, is
the one in the chosen derivation. There is no reduction
of b. In particular P((λx:A.x) u) is A.

For every ordinary derivation of b:T this calculation exists
and P(b) ≡ T. For a plan assigning T one has P(b) ↠ T.
Use induction through ordinary generation for the former
and induction on the plan for the latter. A lambda gives
product congruence. At an ordinary application the preceding
result is convertible to the required Π. Head exposure then
gives convertible codomains and substitution preserves
conversion. For a plan use first-product factorization
as in §79. A final assignment reduction composes. Axiom
and product choices need only be retained at the terminal
of the path. This is a statement about shape. In a
multivalued table P(b) need not allow the product rule
used to introduce a lambda.

### Tracking the assignment

A result can now consist of new leading Π binders with
closure domains and a final closure or literal sort.
Give it the maximum of its component weights, using 0
for a new sort. The new Π nodes alone introduce no lambda.
Any lambda to be visited next is in a component. Its
context includes the preceding binders, with their actual
domains. Start each inspection at the code which contains
the selected lambda, entering images on the way.

At an application on the path push its argument. At a
lambda with an argument pending, match that argument with
the binder. At a lambda with none pending record a new
leading Π. Here matching is a record of the substitutions
on the **assignment** when unwinding. It does not replace
a variable by a term on the path in the subject. At a
variable still in scope, use the declaration. In particular
a binder matched on this walk still gives its declaration.
At a terminal sort or product no arguments can be left.

If the path ends at a slot supplied by an earlier jump,
check the length of the pending list.

* With an empty list, continue this calculation on the
  supplied closure in its own scope. All locally matched
  substitutions fix it and its free declarations. Restore
  any new leading Πs outside it.
* With a nonempty list, call this a **crossing**. The
  supplied expression is asked to take an argument from
  outside its own code. Stop the descent test there.

**If there is no crossing, P(b) has strictly smaller
weight than the component containing λx:A.b.**
For a path ending at a variable in scope do the calculation
in the original open code and then fill the old slots.
This works under all the matched lambdas. Indeed the
assignment of a lambda starts with the written Π, so
popping an application at that Π simply substitutes in its
codomain. Any further exposure commutes with the closing
substitution as in §79. All required exposures in the
open calculation exist by the ordinary typing of the
original body. If the path ends at a sort or product,
the only effect of changing its assigned sort is at the
terminal leaf. No product can be projected from that
leaf. Every new domain comes from a proper subterm of
the selected lambda. Projections use only earlier
declarations, earlier arguments and their subterms.
The assembly bound applies separately to each component.
For the empty-list case recurse on the strictly smaller
image. Use the same calculation there with the root
of the image as bound. The
surrounding domains still satisfy the original strict
bound. This proves the assertion. The calculation does
not need sort uniqueness at any point.

There is a second way to pass the test even at a crossing.
Compute P on the original body, keeping supplied slots
as variables, then fill the answer. If the plan uses
**this very expression** for the recorded request,
the same assembly proof gives descent. In particular
a plan for a supplied head at its exact instantiated
declaration can follow the open spine. At each application
reduce only the domain to meet the actual argument's
assignment as in §8, provided the argument has a plan at
a compatible type. No claim is made that such head plans
are always available.

### The obstruction

Take any trap of [C081](../research/claims/C081.md) and
start at any of its members, with its context and subject
as fresh source. At a request choose a plan at its exact
sort. Such a plan exists by ordinary coverage. Select
a listed request still in the trap. When one of the
descent tests above succeeds, retain that representation
of the next request. Otherwise start afresh there with
its actual ordinary context and subject. No hidden
derivation has been assumed at a listed request. The
ordinary premises of the plan give the new source typing.

**On every infinite continuation there must be infinitely
many restarts.** A final source would give an infinite
descent by (102). At each restart, after the open test
also fails, one of the following is necessary.

1. The body path crosses into an image with arguments
   pending.
2. The recorded assignment is a proper reduct of P(b)
   for the plan on that body.

At a non-crossing site the unreduced assignment would
pass directly. More strongly, among representations
reached from any one starting member by these strict
descents while staying in the trap, take one of least
weight. **Every** plan there lists a trapped request
and **no** trapped entry in any such plan passes a
descent test. This last formulation needs no choice
of an infinite sequence.

In functional tables, and separately in tables with
a product rule for every pair of input sorts, we can
exclude case 2 as a reason to restart. Choose plans
which always record P(b) itself. Here is the existence
argument. Given a D typing, induct on the subject using
generation to build a plan at P convertible to the
given assignment. At a sort target reduce the assignment
to that sort if required. At applications expose the
first Π and join just the domains. At products obtain
the exact prescribed input sorts. At λx:A.b let the
ordinary premises use A:p and b:B with B:q. The body
plan gives b:P in D by soundness, with P ≡ B. If P is
a literal sort, B reduces to it, giving P:q by ordinary
subject reduction. Otherwise correctness of types gives
P:q′. In a [functional table](../formal/FrontierResearch/Uniqueness.lean#L66-L76)
a common reduct of P and B has both sorts, so q′=q by
uniqueness. With all pairs allowed use q′ directly.
In either case record the request at the indicated sort
and return Πx:A.P. This proves the construction, including
when the top target is a sort. It uses no R subject
reduction.

Thus in ★ a failure forces a path on which positive
crossings keep recurring even with this fixed choice
of assignments. Literal local spines, declarations
of earlier variables and zero-argument changes cannot
alone sustain that path. In Ω⁺ the second alternative
must also be investigated. If §7 has a first failed
site, its changed-context body assignment V with the
chosen rule is already a request in the canonical trap
of C081. Start the argument there. At every trapped sort
the two historical endings require the same exact R
typing, since the target has no proper reduct. This
concerns the [historical problem](../research/problem.md);
the printed orientation has its separate answer in
[C001](../research/claims/C001.md).

## 81. Two limits of the descent

### Different first returns in ★

Write τ(A,b)=Πk:((e→A)→e).k (λd:e.b) as before. Let

    S   = (λz:e.z) e
    L   = ΠT:e.Πx:T.S
    Y   = ΠT:e.Πx:T.(λz:T.e) x
    V   = Πf:L.τ(e,f L f)
    Γ   = v:V, y:Y
    m   = λd:e.v y .

All the required judgments have R proofs. Indeed S:e,
L:e and Y:e, and L and Y both reduce to ΠT:e.Πx:T.e.
For f:L the first return of f L f is S. Thus the
dummy lambda can use e→S, lowering its assignment to
e→e for the consumer. This gives V:e. The first return
of v y is τ(e,y L y). Here the inner lambda can use
e→((λz:L.e)y), lowering its assignment for the same
consumer. This gives the needed sorting and m has type
e→τ(e,y L y).

The crossing is at the two arguments to the supplied y.
The actual first return (λz:L.e)y does not reduce to S,
nor S to it. In particular no plan on y L y can give
the open prediction S. A shared reduct e exists, but
choosing it changes the request.

Even the weight can go up. In the source Γ,m number
the template τ(e,f L f) by i, the body of Y after both
products by j and the occurrence of y in v y by k.
They satisfy i < j < k. The first request has weight
εₖ + εᵢ. At the crossing, projecting Y with x supplied
by that same y gives weight at least εₖ + εⱼ, even if
one drops the intermediate alias at f. This concerns
the indicated construction of closures. It is not a
lower bound on every representation of the expression.

### A shortening forced by the sort table

Take distinct sorts r,D,d,s,p,q,u,v, just the axioms

    r:r, D:d, s:p, s:q, p:p, q:q

and the rules

    (r,p,u), (d,q,v), (v,r,u), (r,r,u).

Let W=(λx:r.s) r. This has sort p and reduces to s.
It has **no** ordinary sort q. In the inner lambda
the assigned type of s is convertible to p or q.
If it is convertible to q, its sorting would also
sort q by ordinary subject reduction. Only q:q is
available, and (r,q,−) is absent. In the p case the
application result is convertible to p, so it cannot
be q. This argument includes final conversions and
changes of product representative.

Set U=Πy:D.s. In the R-valid context z:W,k:U→r
the expression k (λy:D.z) has sort r. To form the
inner lambda the first assignment W for z must be
shortened. Its only other possibility in a plan is
s. The rule (d,q,v) then applies. The change really
occurs in an exact sort question. One can even append
a variable declared at the whole expression and use
this variable as body with rule (r,r,u), giving a
request of the form in C081. Adding the fresh mixed
rules of Ω⁺ to a copy of this finite example supplies
no new sorting of W or D, so does not repair the
unshortened choice.

[Finite checks](../experiments/overnight-identity-r2/crossing.py)
give positive R trees for three successive local frames
and for the crossing, compare the complete small reduction
cones, and find positions 32,40,45. They also check the
two R choices at z and formation after shortening.
The examples refute arguments for dropping the two
exceptions without another step. Neither is a trap.
The next question is whether a crossing can keep
returning a live argument on which a later sorting
depends, even after choosing the assignments to avoid
that recurrence.

## 82. An infinite run with the first assignments

**The next test of §81 has a positive answer for first
assignments alone.** There is a single finite R-valid
context in ★ with an infinite sequence of ordinary sort
requests. At each request every plan that records the
first assignment at each lambda must list the next
request. The same statements hold for the fresh e of
Ω⁺. Yet **all** these requests have R proofs. A single
contraction on an assignment breaks the recurrence.
This rules out replacing the quantifier over plans in
[C081](../research/claims/C081.md) by one over all plans
that never shorten before an introduction. In contrast
to the C081 control there is no free unfolding of a
return on the continuing path.

**Related earlier draft.** [Route A, 75d2bc3](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/75d2bc365703da678774a79720352c6a377cf3f6/notes/route-a-demand.md#a-typed-infinite-play-against-every-shallow-choice)
already gives infinite play when only first assignments
are used. It even defeats any fixed depth limit on the
optional contractions, using a continuation modification
of C018. The version below gives exactly three return
steps per index using three neutral variables. It is a
second control for that phenomenon.

### Construction

Use e:e and (e,e,e). This modifies the
[Barthe–Coquand indices of C018](../research/claims/C018.md#a-loop-with-a-visible-identity).
Use the same U, σ, d, Ω, J, plus and S, writing P here
for the predicate constructor. For clarity the common
definitions are

    P A   = A→e                    PP A  = P(P A)
    U     = ΠX:e.(PP X→X)→PP X
    t     = λa:PP U.λX:e.λf:PP X→X.λp:P X.
                a (λw:U.p (f (w X f)))
    σ x   = x U t                  d x   = t (σ x)
    p⁺    = λw:U.p (d w)           S c   = λp:P U.c (p⁺)
    J p   = Πx:U.σ x p → p x       Ω     = t (λp:P U.J p).

Use the following **different E and Δ**. The extra
input to a term of type E x is a function on p(d x).
It receives the value produced by an earlier call.

    E x   = Πp:P U.σ x p → PP (p (d x))
    Δ     = λx:U.E x → e
    T(b)  = (λw:e.e) (Πk:((e→e)→e).k (λd₀:e.b)) .

Each local dummy is fresh. For the three declarations
below use fresh bound names at every expansion. Let Γ
consist, in order, of

    K : Πx:U.Πc:E x.Πf:(E x→e). T(f c)
    C : Πp:P U.Πh:J p.Πl:(p Ω→e). T(l (h Ω h⁺))
    H : Πx:U.Πy:σ x Δ.Πc:E x. T(c Δ y (K (d x) (S c))) .

These three letters denote **variables**. Define
X₀=Ω, c₀=C, h₀=H and

    Xᵢ₊₁ = d Xᵢ       cᵢ₊₁ = S cᵢ       hᵢ₊₁ = hᵢ⁺ .
    fᵢ   = hᵢ Ω hᵢ₊₁       lᵢ = K Xᵢ cᵢ₊₁
    aᵢ   = cᵢ Δ hᵢ lᵢ
    bᵢ   = lᵢ fᵢ
    zᵢ   = fᵢ cᵢ₊₁ .

All equalities below are up to fresh names. In §80
notation the first assignments are **literally**

    P(aᵢ) = T(bᵢ),    P(bᵢ) = T(zᵢ),    P(zᵢ) = T(aᵢ₊₁).     (104)

For the first, introducing the leading lambda of S c
assigns a product whose codomain is the result for
c (p⁺). Applying to Δ passes the iterated plus of Δ
to C. The body of its final T ignores p. The second
formula is direct projection from K. For the third
the leading lambda in h⁺ has body h (d w). Thus H
receives d iterated i times at Ω in its assignment.
Substitute y=hᵢ₊₁ and c=cᵢ₊₁. The remaining K gets
exactly Xᵢ₊₁ and cᵢ₊₂. No step was taken in the
written argument or after the last projection.

### Checking all the ordinary and R premises

Here are details to avoid assuming that an infinite
formal computation starts at a well-typed expression.
The common terms use the elementary typings of C018.
In particular t:PP U→U, σ x:PP U, d x:U, Ω:U, and

    σ (d x) p ↠ σ x (p⁺),       σ Ω p ↠ J (p⁺).

Both equalities follow by applying the displayed t.
Products in E x have sort e, and Δ:P U in R. If
h:J p then h⁺ has an R assignment convertible to
J(p⁺). In the body its argument is d w, giving domain
σ(d w)p and result p(d w). Both sort directly. The
two reductions above justify h Ω h⁺:p Ω by a domain
join. Similarly if c:E x then S c has an R assignment
convertible to E(d x). Its body c (p⁺) gives the
domain σ x (p⁺) and the result PP((p⁺)(d x)). Compare
with σ(d x)p and PP(p(d(d x))). These written types
sort directly and the domains can be joined.

Whenever b:e in R, T(b):e in R. Use e→e at the dummy
lambda and form the product in the argument. This
checks K and C by the preceding calculations. For H
the assignment of K (d x) (S c) is a product with
domain E(d x)→e and return T(f (S c)). It is
convertible to P(Δ(d x)) since T contracts to e.
The call c Δ y expects that domain for the last
argument and has final return e. This checks H and
R validity of Γ.

For precision, let p⁽ⁱ⁾ denote i successive pluses
and Dᵢ(x) denote d iterated i times. The open R
assignments of cᵢ and hᵢ can be chosen as

    Πp:P U.Πh:J(p⁽ⁱ⁾).Πl:(p⁽ⁱ⁾ Ω→e). T(l (h Ω h⁺))
    Πx:U.Πy:σ (Dᵢ(x)) Δ.Πc:E(Dᵢ(x)).
             T(c Δ y (K (d (Dᵢ(x))) (S c))) .

The base is lookup. For the step apply to p⁺ or d x
and abstract again. The exact codomain sortings for
these abstractions are the generic checks of C and H
just made with p⁽ⁱ⁺¹⁾ or Dᵢ₊₁(x) as parameter.
These expressions have their exact R types P U and U
by the displayed definitions. Equivalently use exact
R substitution in those two generic product proofs.
No recursive claim about sorting the next T is used.

Now hᵢ has type convertible to J(Δ⁽ⁱ⁾) by the
σ reduction and the contraction of T. Also cᵢ₊₁ has
type convertible to E Xᵢ, since σ Xᵢ p reduces to
J(p⁽ⁱ⁺¹⁾) and p⁽ⁱ⁺¹⁾ Ω reduces to p Xᵢ₊₁.
Consequently fᵢ has assignment convertible to E Xᵢ→e
and lᵢ has assignment convertible to P(Δ⁽ⁱ⁾ Ω).
The applications in all three calls are therefore
legal by domain joins. Keep the other product field
intact. This proves the R typings (104) as well as
their first-assignment property.

### Which choice escapes?

In each T(b) the dummy λd₀:e.b is written in a
product under k. At this site the plan that keeps
the first assignment must record the next T from
(104) at e, weakened under k and d₀. The same is
true of every such plan. The terminal on the body
path is a variable, so no choice of sort changes
that result. The formation at this site requires
e for the assigned T in ★ and also at the fresh
copy, where these T terms use only the isolated
e fragment. Each requested T is a C081 request
by the actual body typing and ordinary sorting.
For a starting member take the entry on the first
edge, then repeat under the growing contexts.

But each assignment (104) **itself contracts to e**
at the root, without typing the contracted argument
as a subject. Reduce the assignment first. This
gives the exact R proof of b:e, so the elementary
T formation above checks every node separately.
There is no infinite proof here. By C081 no family
of just these requests is a trap.

[The finite check](../experiments/overnight-identity-r2/continuation.py)
uses the actual three declarations and de Bruijn
substitution. It compares nine exact assignments
across three successive stages, checks the one-step
exits and constructs the R proofs of those requests.
As a separate test I used Lean 4.33.1 on stdin with
the existing [Certify.check](../formal/FrontierResearch/Certify.lean#L36-L59)
at fuel 42, using the imports cached at
[d5ffc42](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3).
The sort e for the three declarations in their
successive prefixes and the three exact returns at
i=0 all compared equal to the predictions by
evaluation. This checks six concrete comparisons.
It is neither a Lean proof for all i nor a fresh
kernel replay.

## 83. Can the last argument be discarded in an ordinary typing?

The example suggests a test for a persistent version.
One must prevent disappearance in **any ordinary choice**
of return, even in an auxiliary one-sort typing. Here is
the precise quantifier. It applies to all specifications
including multivalued tables. It strengthens the prefix
test of [C082](../research/claims/C082.md) in a different
direction from the descent in §79.

For a term V let supp(V) be the variables which occur
free in every reduct of V. This ignores sort names but
counts annotations. Some reduct has exactly this free
set. For each dispensable free variable take a reduct
omitting it, then join the finitely many choices.
Further reduction cannot restore a dropped variable.
By confluence this set is invariant under conversion.

Erase just the **names of sorts** to ★, retaining all
other syntax. Every erased reduction lifts with exactly
that shape and those free variables, by
[Collapse.pull](../formal/FrontierResearch/Collapse.lean#L94-L128).
For an ordinarily typable body b in its exact context,
all its ordinary assignments have the same supp. In fact
compute it at **any** ordinary assignment of the erased
body in the erased context. Ordinary derivations
[erase into ★](../formal/FrontierResearch/Collapse.lean#L57-L75)
and uniqueness in ★ gives conversion of all those
assignments. No reflection of R proofs is needed.

**Necessary test.** Fix any trap and any lower bound
on context length. Among its members beyond the bound
whose entire reduction cones stay in the trap, minimize
the length of a prefix G covering the term as in C082.
Take **any** reduct of such a minimum member's term.
There is a lambda in it such that for the immediate body
b the following two conditions hold.

* Every ordinary assignment of the erased b, in its
  actual erased scope, has **no lambda-free reduct**.
* If G is nonempty, write G⁻ for G with its last
  declaration removed. Some variable outside G⁻
  belongs to the supp of **all** these assignments.
  The same variable works at every reduct.

No earlier free variable is discarded from the actual
context. The surviving variable could be bound inside
the term. In particular the second condition says
nothing when G is empty.

To prove this, take a [stable plan](../formal/FrontierResearch/FinitePlanCover.lean#L30-L102)
for the chosen reduct. It has a listed entry whose
whole cone lies in the trap. Use the lambda which
made this entry. Its return B is an ordinary assignment
of b. A reduct of B free of lambdas would have a plan
with empty list by coverage, contradicting the trap.
If any erased assignment had a lambda-free reduct,
join with the erasure of B and lift. Lambda-free
syntax stays lambda-free. Similarly a reduct using
only the shorter prefix contradicts minimality, as
the actual context of the entry is longer. Use the
common support proved above. This proves both claims
at the **same** site. One can more generally transfer
any reduction-closed shape exclusion by the join and
lift argument.

### Consequence for a hidden product

In particular one may type the operator of f a in ★
at a product Πx:A.B, using ordinary conversion and
the erased argument at A. If B has a reduct V omitting
x, then **every** assignment of f a has a reduct whose
free variables are contained in those of V. Indeed
B[a/x] reduces to V. For the whole body one can keep
going through any further applications and lambdas in
the ordinary calculation, testing the final assignment.
A fresh variable in a different declaration or a later
argument can still survive. This is the qualification
in §7.

The same conclusion applies if just the **actual**
instance B[a/x] can forget the variable. For a variable
spine one may also stop before filling an argument.
If a product for its prefix has a codomain convertible
after erasure to a fixed expression independent of the
parameter, every other product for that prefix admits
an erasing reduction of its codomain **before** the
argument is supplied. Compare the products in ★, use
product injectivity, join with the independent expression
and lift. This works uniformly on the whole open
parameter. The arity and the time until the products
agree need not be bounded.

For example the last argument of lᵢ in (104) contains
H, and no reduct of that argument drops H. The operator
and its own earlier arguments use only K and C. If one
keeps a nondependent ordinary product for lᵢ in that
prefix, even an altered return cannot force H through
this application into **all** reducts of the next
request. An erased product with an H-free domain
and H-free constant return is already sufficient.
At a minimum with G ending in H this edge cannot
supply the required site. The same argument blocks
the explicit recurrence through H whenever a forced
step must preserve that variable. For the actual
declarations in §82 one has the stronger literal exit
to e.

This does not remove a hidden failure in another
premise. Nor does an H-free reduct automatically
have an R sorting. In particular [§9](#9-one-use-and-two-ways-back)
allows a fixed one-step erasing return in a reduction
to the full problem. What must change to keep the
cycle in (104) itself alive is the product comparison
at the receiving function, or the supply of H from
a second source.

## 84. Changing an ordinary sort at first products

Here is a way to remove **arbitrary** shortenings from
the second exception of §80 in every specification.
The change needed to meet a sort premise in D can
always follow the following finite tree. Later, finding
an R proof can require reductions outside this tree.
This distinction matters for §82.

Write A ⊳ V when one can do one of the following.

1. Leave A unchanged.
2. Take head steps to a literal sort and stop there.
3. Take head steps to the first Πx:L.N, use L ⊳ L′
   and N ⊳ N′ independently, and return Πx:L′.N′.

Use zero or more head steps, no reduction under a
lambda, and only finite trees. This relation implies
reduction. It is transitive since a visible product
can only be left alone or processed field by field.
The same substitution on both sides preserves it.
Indeed each old head step still takes place and the
old endpoints in 2 and 3 retain their constructors.
Neither assertion requires typing.

**Proposition.** Let Γ ⊢D A:p and Γ ⊢D B:q with
A ≡ B, in any pure type specification. There is a
V with A ⊳ V and Γ ⊢D V:q. Given the first premise,
existence of the second on some convertible B is
therefore equivalent to existence of such a V.

The proof uses the
[Route A labelled comparison](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/d1d82b101d47885e33af9542131c028918ffc5dc/notes/route-a-escape.md#a-finite-test-on-a-proof)
and the ordinary comparison in
[C049](../formal/FrontierResearch/PairedSort.lean#L83-L159).
The point here is to pull their finite tree back to
the **first** products on A itself. This uses neither
finite sorts nor a common labelling of rival R proofs.

### Which finite tree is needed?

Tag each written product in the subject A by the two
input sorts actually used in its D formation. At a lambda
use the formation of its domain from the introduction
premise. Types and contexts in the judgments are still
plain. Ordinary subject reduction carries these tags.
In detail, weakening and context conversion retain all
choices. Substitution copies the argument's tags at each
variable, using conversion to its required type in D.
At a head redex, compare the introduction and elimination
products and convert the argument at the written domain,
then substitute into the body. For reduction of a domain,
use ordinary subject reduction there and context conversion
on the second premise. At an application whose argument
changes, convert back at the original assignment if needed
using ordinary type correctness. The surrounding products
keep their input sorts. This also shows that any raw
reduction from the subject lifts with these choices.

At a common reduct C of A and B keep the tags arriving
from A. Compare the resulting ordinary sort p there with
the ordinary sort q arriving from B. Some further tagged
reduct has a finite tree for (p,q) with these clauses.

* Equal sorts stop with no condition.
* A literal sort has both axioms.
* A product tagged (i,j) has a rule (i,j,p), a rule
  (k,l,q) and comparison trees at (i,k) and (j,l)
  for its fields.

For completeness compare two D derivations on the same
syntax at arbitrary assignments. Either the assignments
are convertible, they convert to two sorts with the
stated tree reachable, or the tagged subject reduces
to a lambda and both assignments convert to products
with its domain and with a comparison on the body for
their codomains. These descriptions survive conversion
of the assignments, prefixing reductions and substitution
with tags copied. Only constructors above the equal
leaves need persist. Induct on the subject. Lookups
agree, axioms give the literal case and products
combine both field trees by compatible reduction.
Lambdas give the last description. At application the
operator comparison either gives convertible returns
or reaches the lambda case, since a sort cannot convert
to a product. Project both codomains by injectivity,
substitute the same written argument in the stored body
comparison and prefix the head computation and beta
step. No induction on a contractum occurs. At the two
sorts p,q only equality or a sort comparison is possible.

### Returning to the source

Induct on this finite tree, keeping a D typing at the
first sort on a tagged **predecessor** of its subject.
At equality keep the predecessor itself. At a literal,
head standardization reaches the literal, which has
the required axiom. At a product take the predecessor's
first head product. It reduces to the tagged product
of the tree by [head factorization](../formal/FrontierResearch/TwinStream.lean#L41-L49).
In particular its tag is (i,j), so ordinary subject
reduction and inversion give its two actual D typings
at i,j. Apply induction on the **two smaller trees** to
its fields. Transfer the new body sorting from the old
domain to the newly shortened one by ordinary context
conversion, and form at (k,l,q).

The head facts work with tags since a product is inert.
For example encode a tagged product as a product with
the same domain and a second, vacuous product carrying
the tag as a fresh sort in its domain, shifting the
encoded body under this extra binder. Reductions and
substitution lift and project. For reaching a literal
one may encode that particular sort by a product with
a fresh constant tag, or use head standardization
directly. These are raw reductions only. This finishes
the proof. A bare assignment which is a literal sort
without a supplied p needs no use of the proposition
if it is convertible to B:q. Then B reduces to that
sort, giving its sorting at q directly.

## 85. What must cross in an arbitrary specification?

**Plan consequence.** In §80 for each ordinarily typed
request there exists a plan at the prescribed sort in
which every entry at a lambda with body b is obtained
by P(b) ⊳ V. P is the first assignment of §80 using
the actual terminal sort choice in the plan. This is
an existence assertion for plans with ordinary requests.
It does not restrict winning R proofs in the game of
[Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/75d2bc365703da678774a79720352c6a377cf3f6/notes/route-a-demand.md#a-local-test-for-both-endings).

Given Γ ⊢D m:T build by induction a plan assigning Q
with P(m) ⊳ Q and Q ≡ T. Keep the actual terminal
axiom or product choices. Lookups are direct. At a sort
target one may expose that literal for free in ⊳.
This suffices at the two inputs of a product. In an
application the function plan assigns a type convertible
to the required product. Expose its first product.
Since P(f) ⊳ Qf, the first product of P(f) has a
codomain related by ⊳ to this one. This follows in
the leave case by equality and otherwise from clause
3. Join just the domains for application. The actual
argument is unchanged, so stability of ⊳ by substitution
gives the assertion for the result.

At a lambda use its ordinary domain sort and let B:q
be its ordinary codomain premise. The body plan gives
Qb ≡ B. By plan soundness and correctness of types
Qb has an ordinary sort, or is a literal sort. By
§84 choose Qb ⊳ V with V:q in D. Reduce the body
assignment to V and **record V:q**. Transitivity
gives P(b) ⊳ V, and the assignment Πx:A.V has the
claimed relation to the first one. This proves the
plan consequence for partial multivalued tables too.

### Following the shortened entries

This gives the following refinement of the restart
test. Use just the plans constructed above. As well
as entering an image with arguments still pending on
the body path of §80, allow two further reasons to
restart.

* While following the chosen ⊳ tree, weak-head
  computation reaches an old supplied expression in
  function position with a nonempty list of pending
  arguments from outside it. The image must then
  reduce to a lambda, since the computation reaches
  a product or a sort.
* A binder left over in a product built by the
  calculation is used as a head with arguments on
  the body path of a later request. Count this if
  its domain was changed by a previous ⊳ tree. Its
  variable may still be literally the same.

Here are the representation details for the second
point. Use product trees with closures or new literal
sorts at their leaves, taking the maximum component
weight. At a product built outside the source code
give the bound variable an explicit reference to the
**current domain tree**. This includes a product left
by an unmatched lambda and a product split off during
a ⊳ calculation. Count the referenced domain as a
supplied entry in (102) wherever the binder occurs
in an environment. Read the entry back as a variable.
Retain whether its domain has been changed from the
original instantiated declaration. The graph remains
finite and acyclic since the domain precedes its
binder. With an unchanged declaration, the original
open calculation is still available. With a changed
one and no pending argument, use its domain tree as
the answer to lookup. This tree is strictly below
the closure which refers to it. With arguments we
allow the stated restart. The codomain syntax alone
would not justify looking up an old domain.

For clarity, take the following two weight comparisons
in order.

1. **Producing P.** Without either kind of body-path
   restart, the construction of §80 still strictly
   decreases weight. For an unmatched lambda the
   new reference points to a domain assembled from
   earlier positions and intact images. Later pieces
   may refer to that domain, which still uses only
   earlier positions and those same images. Freshness
   excludes a reference to the new binder inside an
   old image. On a zero-argument lookup of a changed
   declaration, the current domain is an old entry
   and is used intact. Zero-argument passage into a
   supplied term recurses at its own smaller weight.
2. **Following ⊳.** Without the weak-head restart this
   does not increase weight. For a closure of index i
   leave the old supplied images opaque. A head
   computation to a literal or product either takes
   place on the open code or reaches an image. In
   the former case a literal has weight zero and the
   two product components are assembled from positions
   before i and the old images. This includes a
   product already at the root. Give the body the
   new reference to the domain as above. If the head
   reaches an old image with no pending argument,
   continue on that whole smaller image. A variable
   standing for a product binder cannot head-reduce
   to either constructor. When splitting an existing
   product tree, process its domain first. Retarget
   the references in its body to that new tree and
   flag a changed domain when appropriate. This
   preserves the syntax of the body, as the variable
   stays a variable. All weights in that body weakly
   decrease by monotonicity of maximum and addition.
   A later declaration referring to that variable
   still contains the same variable. Process the
   body in this updated representation. These steps
   are justified by induction on the finite tree
   of operations, including entries into images.

Thus a proper shortening **alone** no longer justifies
a restart. Any trap, in any specification, has
continuations with infinitely many of the indicated
uses with arguments. As in §80 one can instead take
a least weight before the next restart. The availability
of these plans suffices because a trap meets **every**
plan. The argument does not infer that the first
assignments or their selected shortenings are R-sorted.

## 86. How far and where must the sort change go?

Use the table 1563 of the
[delayed example in Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/b9d581ccdcafa9c57c91bd2be904813b1ac547b0/notes/route-a-copies.md#try-to-falsify-the-test)
with axioms 0:0, 0:1, 1:1 and rules 000, 101, 110.
The following finite inputs isolate two issues about
ordinary sort choice. Neither gives an EP counterexample.

**No fixed depth.** In V:1,d:0 put

    B = (λz:1.z) 0,     F(X)= V → (B → X),     Aₙ=Fⁿ(B).

B has only sort 1 by generation, and contracts to 0.
Aₙ has only sort 1. At every layer the two domains
at 1 switch the result sort twice. To get sort 0 at
a reduct of F(X), the outer rule must be 110 and
the inner one 101. This forces sort 0 on the residual
of X. Even if a domain B has contracted, it can still
use 0:1, and no other pair of rules suffices. Thus
every reduction attaining sort 0 on Aₙ must change
the innermost B, at depth 2n. That step alone works
by ⊳. In the extension z:Aₙ the term λr:d.z requires
this change even for a plan, since only 000 starts
with 0. The chosen reduct has an R sort and the
lambda has an R typing.

**A call in a domain.** Add distinct sorts a,t with
axioms a:0, t:1, t:a and rule (a,a,1). Put

    L = Πx:1.1,    j = λx:1.x,
    M(f,y) = (λr:d.λx:f 0.t) u y .

In d:0,u:d,f:L,y:f 0 this has ordinary sort 1
but cannot have ordinary sort a. For output a the
inner lambda would need type convertible to
Πx:f 0.a by generation through both applications.
A convertible product can only have a domain sorted
at 1 and a codomain sorted at 0. Indeed f 0 is normal
with only sort 1 and a has only sort 0, so use
confluence and ordinary subject reduction. The
product therefore has only sort 1. It cannot serve
as the codomain of the outer lambda with domain d.

Substitute j for f. Now M(j,y) has **both** sorts
by R, and every plan for a must open j 0 in the
assigned product of the inner lambda. At that lambda
use t:a and get Πx:j 0.a of sort 1. Lower its domain
to 0. The new product has sort 0, hence works for
the outer lambda. Match y by lowering its assignment.
Conversely t:1 gives final result 1, and leaving
j 0 unchanged in the a case would require the absent
rule with inputs (0,1). This use with an external
argument occurs inside ⊳. The path through lambda
bodies ends at the literal t.

For a source of the specialization take
v:Πf:L.Πy:f 0.M(f,y) after d,u and before y:j 0.
This declaration has R sort 0 by the open choice at
1. The first return of v j y is exactly M(j,y).
Also M(j,y):a can itself occur as a request using
(a,a,1) and a fresh variable declared at M(j,y).
This tests a **fixed** request. If allowed to shorten
M(j,y) before asking, one can simply expose t.

[The checks](../experiments/overnight-identity-r2/sortcuts.py)
compare all compatible reducts with the ⊳ choices
on the depth examples for n=0 through 6. There are
2ⁿ ways of reaching sort 0 among 2ⁿ⁺¹ reducts in each
case. The other domains need not stay put. The code
also checks the R assignments in the second example
and tests both choices of domain. The comparison tree
and plan arguments are ordinary proofs only.

## 87. Keeping the choices at an unchanged head

**What this removes.** In §85 a sort change can enter
a supplied function while checking a type. I now rule
out charging this event to a lambda whose **body path**
in §8 stays in its code and ends at an unchanged
variable, a sort or a product. The assertion is for
a choice of plans throughout the run, including requests
generated by earlier plans. It applies in arbitrary
tables. It needs the labels of §84, not only the
existence of some ordinary type for each closure.

### Replaying just one path

Fix an ordinary substitution ρ into an ordinarily valid
context. Take a plan on open code s:T. Follow the written
path from s through lambda bodies and the function
children of applications. Suppose the terminal is a
sort, a product or a variable available at its **exact**
instantiated declaration by a plan. At a locally bound
variable use lookup. Then one can get a plan on sρ:Tρ,
recording the **exact instances** of all the lambda
entries on this path.

Replay it from the terminal. Use the same axiom or
the same product rule, obtaining plans at the exact
input sorts by ordinary substitution and coverage.
Follow assignment reductions by substitution. For a
lambda, similarly get the exact domain sort and lift
the map by the fresh variable. The actual body has
the exact instantiated return by this replay. The
recorded sorting is ordinary, so ordinary substitution
suffices. At application only the operator needs the
exact answer. A plan for the unchanged actual argument
at a compatible assignment suffices, by lowering the
domain alone and joining the argument assignment as
in §8. This leaves the exact result. Subplans off the
path may use any of these compatible choices.

The exact-head hypothesis is sufficient for that
statement. For the strict weight bound below use it
only at a variable **remaining a variable at its
unchanged declaration**. Entering a supplied term can
itself introduce new lambda entries.

### Carrying the right ordinary choices

Fix once a tree of ordinary generation choices on the
finite source of §79, including the declarations. Use
the actual body assignment and domain sort at each
lambda and the actual formation inputs at each product.
Final conversions are allowed. All these data are
finite. Use two kinds of representation.

* For a closure require each supplied term to be a
  closure with its own source proof. Its proof's type
  after filling its own slots must be **convertible**
  to the receiving instantiated declaration. At a
  retained variable allow the changed declaration
  of §85, also convertible, with its formation recorded.
  These requirements hold recursively. A closure can
  then be used at the type of its source proof after
  filling, up to conversion. Indeed each receiving
  declaration is ordinarily sorted by induction on
  the prefix, so ordinary conversion gives a typed
  map.
* For a sort request allow such a closure whose carried
  type converts to the requested sort, a literal with
  its axiom, or an explicit product tree of §85 with
  a formation rule and representations of both field
  sortings. In the closure case the type reduces to
  the requested sort. For a nonliteral type use
  correctness of types, subject reduction on the type
  and ordinary conversion. A literal already agrees.

These conditions preserve **one particular ordinary
choice**, not every possible assignment of the actual
term. Here are the operations used below.

1. **Exposure.** Start at a closure carrying a sorting
   at p. On reaching a first product, one obtains its
   source formation at p with both field closures
   carrying their indicated sorts. To check this,
   maintain a head closure and pending argument
   closures with the ordinary application premises
   connecting its carried type to the result up to
   conversion. Splitting an application pushes its
   own argument with those premises from generation.
   Following a supplied entry preserves the comparison
   by the first condition. At a lambda use product
   injectivity and convert the next argument to the
   instantiated annotation, sorted by the source
   premise. Extend with that argument closure and
   continue on the body. This retains the comparison
   on the return by substitution. At a product the
   stack is empty and its literal output agrees with
   p. This is also the input labelling carried by
   ordinary reduction in §84. The same reasoning
   applies to a literal.
2. **Projection.** At an exposed or already explicit
   product, filling the binder by an actual argument
   with carried assignment convertible to the domain
   keeps the codomain sorting represented. Substitute
   in every closure environment and every reference
   to the binder. Existing compatibility equations
   persist by substitution. This also works if the
   product used a shortened domain. At a retained
   binder, changing its domain to a sorted reduct
   instead keeps all these comparisons by ordinary
   context conversion. Use the new domain for lookup.
3. **Choosing a new sort.** Suppose the represented
   expression has a sorting at p, and a convertible
   expression has an ordinary sorting at q. Run §84
   with exactly the first proof supplied by the
   representation. Use operation 1 when the comparison
   requires exposure. At equal leaves retain the
   representation itself. At a literal use the desired
   axiom. At a product build the explicit product
   with the new rule, recursively using the represented
   **old** field choices as inputs and updating the
   domain references. Thus the output at q again
   has a representation. This step need not attach
   a different generic proof to any unchanged closure.

These operations concern D, even if the problem being
tested asks for R. In particular the third step gives
a selected representative, not an R proof for it.

## 88. Which events survive when the choices are kept?

Start with any member of any trap and its ordinary
proof and context as source. One may use the following
policy at **all** successive requests.

* At a lambda whose path in its current code ends at
  a variable still at the original instantiated
  declaration, or at a written sort or product, the
  request strictly decreases weight. This holds
  regardless of the number of arguments and of the
  sort table.
* A restart therefore needs a body path reaching a
  supplied entry or a binder whose domain has changed.
  If no such entry takes an argument on the path,
  the sort calculation must use an incoming function
  with an external argument. Mere use at zero
  arguments in both calculations still gives descent.

As always an applied supplied function is a possible
obstruction, not evidence of a failure. A restart
means we need a new finite source for this choice of
descent proof.

### Constructing the policy

At a represented literal or explicit product use the
recorded formation. At a closure use the fixed source
proof, asking for an assignment compatible with its
instantiated type. Reduce to the literal at a sort
goal. Throughout the construction retain a represented
ordinary sorting of the **returned assignment** if
it is not a bare sort. The representation of a
returned assignment and a plan on the subject are
different objects.

To see that this is possible first follow the
construction of §85 on the actual term, using the
carried ordinary choices. A retained variable returns
its actual declaration with its formation. At an
image continue on its own closure, which has the
required type up to conversion. Variable aliases
terminate since environments are finite trees. At
a sort or product obtain the chosen literal. At
a lambda the body returns a type compatible with
the instantiated ordinary codomain. Use operation
3 of §87 at the requested sort, or the axiom
obtained by ordinary subject reduction for the bare
sort case. Record this new represented sorting.
Construct the assigned product with the actual
annotation and that codomain. At application expose
the operator's assigned type by operation 1 if
necessary. The argument's carried type and its
plan assignment both agree with the required domain
up to conversion. Use the latter for the domain
join, the former for operation 2. There is no need
to provide a sorting of the intermediate domain
join. Only the unaltered projected codomain has
to retain its representation.

Now choose **when** to do this work on the open
code. At the beginning of a written path in one
closure, if it ends at an unchanged variable or
a written sort or product, do its whole calculation
there **before filling the slots**. The same
construction on the open syntax uses the fixed
generation choices and gives represented returns.
Replay the path by §87. Off-path children use the
present policy recursively on their actual closures,
with the carried ordinary choices. At a lambda,
for example, the domain receives exactly its
original input sort. Fill the representations of
the path returns as well. All their equations are
preserved under substitution. In particular an
older variable in a recorded type can now have an
image with a different but convertible assignment.
It is the **term** of that image which goes into
the type. At the terminal lookup on the path the
unchanged declaration is literal, as required.
If a path does reach a supplied or changed head,
use the actual construction at that node and
reconsider the policy on the children. This is
recursion on the written syntax after filling, with
whole-slot aliases followed first. No recursion on
a listed request is involved in making a plan.

For each lambda on a replayed path, its own entry
was made before returning its product to the
enclosing operators. Its assignment calculation
uses only code earlier than this lambda. The
variable declaration or the literal starts it.
Application uses earlier arguments and head steps,
and any sort change follows a finite tree on these
same pieces. Synthetic references stay within the
assembly as in §85. Filling the slots now uses
the old entries intact. Equation (102) gives strict
descent. This argument is local to the lambda,
even if the enclosing operator is later passed
other arguments.

The choices still satisfy the first-assignment
bound of §85. Along a replayed path the first
assignment commutes with filling, and ⊳ is stable
under substitution. All other nodes use exactly
the induction there. For the second bullet one
can also check the weight directly. When no
argument is pending on entering an image, outer
matches of fresh binders do not substitute into
that image or its free declarations. The path
within the image has its own smaller root as
bound. A changed lookup alone gives the already
counted declaration. New wrappers use earlier
domains. Projection at a matching binder only
inserts earlier argument syntax into these
wrappers, leaving the old entries intact. The
weight comparison for ⊳ in §85 applies until
a head computation actually applies an incoming
expression. This proves the second bullet.

Choose a trapped entry on the resulting plan.
The chosen representation supplies the next
ordinary choices, so one can repeat the policy.
Consequently infinitely many restarts as described
are necessary on any such continuation. As before,
a least weight reachable before restarting suffices
to express the obstruction finitely.

**Check against §86.** The actual M(j,y) allows
sort a while the original M(f,y) does not. So it
would be false to replay the open calculation at
an arbitrary different target. From the represented
projection v j y the available sorting on the leaf
is 1. When a is required, operation 3 exposes t
and uses t:a. This prevents a demand for the new
sort from being silently passed to the old code.
If one starts the whole problem afresh at M(j,y):a,
the initial code already contains j and has its
own ordinary proof at a.

**Connection with §7.** Marking an argument is
insufficient even if that argument appears in
subsequent type calculations. The policy forces
repeated use on the body path, allowing new marks
as projections fill slots or product domains
change. It does not force every such mark to
refer to the original h. The remaining possibility
with zero pending arguments in the subject involves
a real application in a type which could not be
treated at that site by the open replay.

**A replay with a genuine change of sort.** In
the extended table of §86 set

    E=(λu:a.0)t,   L₀=Πx:1.0,   L=Πx:1.E,   j=λx:1.d,
    U(g)=(λw:L₀.0)(λs:1.g 0),   B(g)=(λu:1.u)U(g).

Use d:0,h:Πg:L.B(g). E has only sort 0, since a has
only sort 0. So L has sort 1. In the extension f:L
the abstraction supplied to U has type L₀ by lowering
E to 0. U has both sorts and B only sort 1. Thus h's
declaration has sort 0. In the open λr:d.h f and
the instance λr:d.h j one must lower the return
B to a type having sort 0. In both cases the only
such ⊳ choice is 0. The same two open head steps
work. The actual j has type L₀, cannot have type L
by R, and still yields the literal return B(j)
before those steps. In particular j 0 produces an
extra redex inside the discarded argument. No step
there is needed.

[The replay check](../experiments/overnight-identity-r2/sortcuts.py)
finds 4 reducts of B(f) and 6 of B(j). Outside ⊳,
U itself works in both cases, and the additional
contraction in U(j) gives another answer. Replacing
E by (λu:0.0)a would let E have **both** sorts,
since the domain 0 can itself use sort 1. The check
includes this control.

## 89. A bare use that forces a product to open

16 December 2026. This concerns **historical** EP in
[the rules of the problem](../research/problem.md).
It answers a local question left in §88. Can the argument
count be zero at the supplied head, yet every plan require
a call across a substitution in the assigned type?
**Yes.** In fact deciding whether the forced entry below
has any successful reduct is already equivalent to the
universal question. This is a reduction, not a failing
input. There are arbitrarily long finite chains in §91.

### The sort that forces a step

In any specification let q be a sort with no axiom q:t.
No application has even ordinary type q. Otherwise
generation through conversions gives an operator of
product type Πx:A.B and an argument a:A, with B[a/x]
convertible to q. Correctness of types, product inversion
and substitution give B[a/x] some ordinary sort. It
reduces to q. Ordinary subject reduction and generation
give the missing axiom.

Consequently for arbitrary raw A,b,a, if

    (λx:A.b) a ↠ U     and     Γ ⊢D U:q ,

then b[a/x] ↠ U. A reduction leaving the outside application
cannot work. At the first outside step the reduced body
receives the reduced argument. This instance reduces from
b[a/x] by compatibility and substitution. This argument
allows all reductions in the argument and annotation.

I tested these two statements on stdin in Lean 4.33.1
using [Root.fromApp and Root.fromLam](../formal/FrontierResearch/Root.lean#L20-L44)
and [ordinary generation](../formal/FrontierResearch/Uniqueness.lean#L10-L47)
from the existing imports at
[d5ffc42](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3).
Both `Only89.noApp` and `Only89.forced` checked with
`propext` and `Quot.sound`. These names were local to
the test. No kernel replay or check of the construction
below is claimed.

### A fixed extra table

Start in any system with e:e and (e,e,e). Add six fresh
sorts r,c,p,q,d,α. Add exactly

    r:c      p:e      d:α
    (c,e,p)  (c,e,q)  (α,q,e)  (q,e,e)  (e,p,e)  (p,e,e).

In particular q has no axiom. All old R judgments still
hold. Conversely, in an old context any R typing of an
old subject assigns an old type and holds in the old
system. Induct on the derivation. No old axiom source
and no pair of old product inputs has acquired a new
output. At introduction first use induction on the
body. Its assignment makes the product in the other
premise old as well. Application substitutes only old
syntax and reduction introduces no new sort. Weakening
and lookup use old declarations. This reflection needs
no assumption about old ordinary conversions.

The following calculation takes place in the extension.
Use an R-valid Γ with

    Γ ⊢R A:s     s ∈ {e,q}       Γ ⊢R a:V     V ≡ A
    Γ,x:A ⊢R b(x):e .

Write b(x) for an expression with the indicated variable.
Use fresh, unused binders s₀, w and t. Put

    N=b(a)                 M=(λx:A.b(x)) a
    L=Πx:A.p               j=λx:A.Πs₀:r.b(x)
    C=j a                  P=Πs₀:r.N                W=Πs₀:r.M .

Here L:e, j:L, M:e, C:p and W:q in R. Use (c,e,p)
inside j and (c,e,q) for W. The product types for the
two lambdas form at e using p:e and e:e. Join the
domains alone at a. Both C and W reduce to P, each
by a single step. By ordinary subject reduction P
has both sorts p and q. By the opening lemma **any**
reduct of C ordinarily sorted at q reduces from P.
In particular C itself has no ordinary sort q.

### A hidden declaration

First add h:Πf:L.f a, an R-sorted declaration by (e,p,e).
Define, in Γ,h,

    K = (Πt:d.W) → e
    B(y) = Πk:K.k (λt:d.y)           u = h j
    O = λf:L.λG:(Πv:f a.e).G (h f)
    F = λy:W.Πw:e.B(y)
    Z = O j F .

These terms have the following R premises.

* In f:L the type f a has sort p and h f has precisely
  assignment f a. Thus the annotation for G has sort e
  by (p,e,e). The innermost application returns e.
  Abstract twice using (e,e,e).
* In y:W, λt:d.y has type Πt:d.W by (α,q,e). Hence
  K:e and B(y):e. Form Πw:e.B(y) at e, then assign F
  the product Πy:W.e by (q,e,e).
* O j expects Πv:C.e. Join its domain with the type
  of F at Πv:P.e. This gives Z:e without asking for
  any R sorting of P.

The three weak-head steps give the **first** product

    Z ⇀ (λG:(Πv:C.e).G (h j)) F ⇀ F (h j) ⇀ Πw:e.B(u).

Thus after adding z:Z the first return of z e is
exactly B(u), and z e has this R assignment. Also
B(u):e in D by substitution into B(y), using u:C and
W:q with C ≡ W. This is a genuine listed request at
the introduction in λl:e.z e, weakened under l.
For this plan, sort e exactly in the domain, use the
given body assignment and its ordinary sorting.
All contexts before that request are R-valid.

Follow the original pieces of code in the three
steps. In B(y) the body is the **bare** y. Its image
is h f with f supplied by j. The head h is unchanged.
In that image the occurrence of f is only an argument.
But the assigned type is f a, and at the actual value
this becomes j a. Generic f a is neutral, has only
sort p and has no convertible representative sorted
at q. Indeed such a representative would reduce to
the same neutral at q. The use at q is made possible
by the *later* binding of y. In the actual introduced
lambda, no rule except (α,q,e) works. Every assignment
of u by a plan reduces from C by lookup and projection.
The entry therefore **must** expose j with the outside
argument a. Taking P itself works as an ordinary entry.
This is the second alternative of §88. Treating the
whole actual u as a fresh source would lose the
distinction between f and j.

## 90. Exactly what recovery of that entry would prove

For each input of §89 the following are equivalent.
Keep the actual context of each expression, adding h
for B(u) and z for the last two tests.

1. Some reduct of N has R sort e in Γ.
2. Some reduct of C has R sort q in Γ.
3. B(u) has R sort e.
4. Some reduct of B(u) has any R typing.
5. λl:e.z e has R type e→B(u).
6. λl:e.z e has any R typing.

If N ↠ N′ with N′:e in R, form Πs₀:r.N′ at q.
This proves 2. Conversely the opening lemma puts
any witness for 2 below P. Invert the product. The
only rule ending in q is (c,e,q). Strengthening
removes the unused binder from the second premise,
giving 1.

Given a witness V′ for 2, assign u first C and
then V′. The actual λt:d.u can use Πt:d.V′ by
(α,q,e). Since W ≡ V′, reduce the two domains to
a common reduct in the call to k. This proves 3.
In particular the terms W and V′ need not have a
common **R-sorted** reduct for this argument. The
implication 3 to 4 is immediate.

For 4 to 2 take **any** successful reduct. Its
outer product remains, k stays a variable, and
the argument remains λt:d.h j′ with j ↠ j′.
Changes inside K do not matter. Product, application
and introduction inversion yield a body assignment
U with an R proof of U:q, since d has only sort α.
Every assignment of h j′ reduces from j′ a by
[variable and application inversion](../formal/FrontierResearch/Pair.lean#L17-L47).
It therefore reduces from C. The term U uses no k,
t or h, since C is from Γ. Drop these binders by
[strengthening](../formal/FrontierResearch/Thin.lean#L116-L131).
The same proof works if the starting context has
additional unused declarations. This argument does
not assume subject reduction for R.

Now 3 gives 5 by the exact first return and (e,e,e).
Clearly 5 implies 6. In 6 the introduction sorts
some assignment of z e. This assignment reduces
from B(u) by first-product factorization applied
to Z, including reductions before the product was
exposed. Drop l,z to obtain 4.

### Universal scope

Over the single extended table built from Ω⁺, it
suffices to ask for **any one** of these six
conclusions on all the following closed base inputs.
Take [C106](../research/claims/C106.md)'s D=J→J′,
i=λs:J.s and any b:e in R under x:D, in the old
table. Use A=D and a=i. In particular A:e and
i:J→J with D ↠ J→J. Only b varies.

If historical EP holds universally then B(u):e
in D gives 3. The two endings at a literal sort
both require this exact R judgment. At the outside
lambda they both require at least 6, and 5 gives
the ordinary target itself. Conversely, on universal
failure, C106 gives an old b for which no reduct
of b(i) has an R sort. The reflection argument of
§89 preserves this exclusion, so **all six** tests
fail. This proves the equivalence. One can likewise
start with ★ to test historical EP in ★ by these
restricted inputs. For that direction use EP in
the base on N:e in D, then 1. No assertion about
all inputs of the extension follows from EP in
the base.

This also explains the scope of the reduction.
Requiring a sorted response to every individual
such step already tests historical EP. Inferring
that there must be a positive crossing somewhere
later in every infinite trapped play is a different
question. The finite construction does not rule
out that inference. The
[printed display](../research/claims/C001.md)
remains separate.

## 91. Any finite number of consecutive forced openings

**Claim.** For each n ≥ 1 there are n successive
necessary entries as above in the same enlarged
table. Every plan for the starting sort request,
even after arbitrary reductions of its term,
lists a request at q for a reduct of the first
displayed product P. At each such request the
same assertion holds for the next product, until
all n are reached. Contexts grow by the actual
binders. All n original tests can have successful answers.
Equally, on a base failure as in §90 all n can
fail, by applying the equivalences successively.
The length n is chosen before making the input.

### Passing the actual image on

Number the innermost construction 0. Keep only
the h declarations on the way out. Write Aᵢ,aᵢ,bᵢ,
Lᵢ,jᵢ,Mᵢ,Wᵢ,Cᵢ,Pᵢ for the data of §89 at stage i.
Use hᵢ, uᵢ=hᵢ jᵢ and Bᵢ(y) for the remaining data.
After declaring hᵢ set

    Aᵢ₊₁ = Wᵢ       aᵢ₊₁ = uᵢ         bᵢ₊₁(x) = Bᵢ(x) .

These are legal inputs. Wᵢ:q, uᵢ:Cᵢ with Cᵢ ≡ Wᵢ,
and the open Bᵢ(x) has R sort e under x:Wᵢ.
In particular the restriction to s ∈ {e,q} was
deliberate. The next product on opening is

    Pᵢ₊₁ = Πs₀:r.Bᵢ(uᵢ) .

To keep the origin of uᵢ visible in the next
projection, give h₀ the declaration of §89 and
declare hᵢ₊₁ at

    Hᵢ₊₁ = (λf:Lᵢ.Πg:(Πx:f aᵢ.p).g (hᵢ f)) jᵢ .

Its first product is exactly

    Πg:(Πx:Cᵢ.p).g uᵢ .

Its domain is convertible to Lᵢ₊₁. The general
property needed of hᵢ is just this. Its declaration
has R sort e and a first product with domain
convertible to Lᵢ and codomain f aᵢ at the bound
variable f. Hence hᵢ f at f:Lᵢ returns f aᵢ by
joining just the domains. In Hᵢ₊₁ this has sort p.
Use (p,e,e) to form the domain for g and (e,p,e)
to form the product. Abstract using (e,e,e) and
apply to jᵢ. This proves the general property by
induction. It also justifies O at each stage.
On the converse side every assignment of hᵢ jᵢ′
for jᵢ ↠ jᵢ′ still reduces from Cᵢ, by first-product
factorization. Thus §90 applies unchanged.

Use Z and z only at stage n−1. Start with the
corresponding Bₙ₋₁(uₙ₋₁) at e, weakened as in §89.
In any reduct of Bᵢ(uᵢ) the introduction at
d is still present. The argument of §90 from 4
to 2 applies to plans up to the ordinary q entry
at this introduction. Indeed the plan rules use
the same projections and assignment reductions.
The opening lemma puts that entry below Pᵢ.
For i positive this is still a product, with
body a reduct of Bᵢ₋₁(uᵢ₋₁). Any plan there has
a subplan at that body, at sort e by (c,e,q).
This proves the assertion for all n. On the
unshortened route from each Pᵢ down through the
next B, the y slot is supplied by hᵢ₋₁ f from
Hᵢ, with f supplied by jᵢ₋₁. No argument is
pending at y. All n uses in the type require
the respective jᵢ aᵢ to open. With different
reductions we assert the necessary **terms up
to further reduction**, not unique histories
of the occurrences.

There is no claim of an infinite trap in this
example. The h declarations form a finite list.
In particular a measure counting how far back
one goes through these declarations can decrease
through the whole example. The construction
refutes a fixed bound on the number of consecutive
forced steps of this kind. It does not refute
a bound depending on the source.

### Finite tests and a way to break the example

[The script](../experiments/overnight-identity-r2/forced.py)
checks the three steps to each hidden first product,
the exact assignments, the next product on opening,
the distinct convertible domains in H and positive
R witnesses. One base is A=a=e, b(x)=x. The other
uses D and i of §90 with b(x)=Πv:(D→e).v x. Here
b(i) has R sort e by a domain join. The small runs
in the script use three stages each. During testing
both also passed at five. This is positive evidence
only. The quantification over all plans above is
an ordinary argument.

For a control add q:e. Then j also has type
Πx:A.q by (c,e,q) and the same outside formation
as at p. Consequently C already has R sort q. At
the lambda in B(u) one may record C without opening
it. The script checks this alternative on the fixed
input. Merely tracking a mismatch in the two product
rules would miss this exit.

## 92. Following the argument through the hidden product

One natural way to turn §91 into an infinite
obstruction is impossible. There need not be
different preceding declarations at successive
steps. There can be arbitrary intervening
computations inside the type. What matters here is
**which term supplies the next first assignment**.

Use a single finite source and the representations
in §§79–80, allowing the changed references of §85.
Start with a represented term u. Follow its body
path to compute P(u). Require that no supplied or
changed head takes an argument from outside its
piece on this path. Arguments to unchanged
variables are unrestricted. For example in
§89 use h f with f supplied by j. Now examine
the finite operation P(u) ⊳ V. Stop just as
weak-head computation would use an old supplied
function with at least one outside argument, as
in §85. For this test stop at the first such use,
before inserting the argument into that function.

Consider the function and the arguments already
on the stack at that time. Call any of those
terms v. Keep its representation, including the
bindings of its free variables. One may weaken
it, or rename it preserving the represented
declarations. **There is no infinite sequence**
repeating this procedure with v as the next u.
One may use a represented subterm of v in its
own scope too.

Indeed the strict decrease for P in §80 works
from the root u itself. An unchanged lookup
starts earlier, a terminal sort has weight zero,
and domains and arguments use proper subterms.
When passing through a whole image at zero
arguments the image has smaller weight. Changed
lookup uses the already counted domain. In the
open assembly case all intermediate head
closures and all stacked arguments before entry
into an old image use earlier code around intact
leaves. The same bound applies when starting
the next head computation on a component of the
result. In §85 splitting products, entering
whole images without arguments and retargeting
domain references preserve the weak bound.
Thus the function about to be entered and
**each** stacked argument have weight strictly
less than u. Apply (102) in the same finite
order throughout. This argument compares u to
v directly. No bound is needed on the weight
of the product produced *after* the call.

### Which intervening syntax is harmless?

Suppose, more generally, that the next first
assignment equals P(v) with the same sort choice
and declarations. One may use v directly for
its calculation, keeping the above origins for
the following step. In particular suppose the
next body is built around v by lambda bodies
and function positions with fresh binders not
free in v. On the way from the outside to v,
push on applications, pop on lambdas. Require
no unmatched lambda and an empty final stack.
Then the two assignments are literally equal.
Each matched pair projects a freshly made Π,
substituting into the return. On reaching the
tail P(v) all such substitutions fix it, since
they fix v and its free declarations. The
intervening arguments may be dependent. One
can also read this by induction, decomposing
a balanced path into successive matched pairs.
This is a statement about first assignments.
It does not replace the subject of a plan
with v or remove subsidiary requests.

For §91 take uᵢ=hᵢ f in the code where f
receives jᵢ. The head hᵢ is unchanged. The first
assignment is f aᵢ with that substitution. At
the forced opening the sole stacked argument
is aᵢ, and precisely this argument supplies the
next body. Its representation hᵢ₋₁ f′ comes
from the open projection of Hᵢ. Thus all the
steps down the list qualify. A recurrence
which keeps the same explanation for **every**
successor cannot work, even if the called code
is reused. This leaves a real possibility when
the newly exposed function builds the next
body by combining its own code with the
argument. An example of the difference is
h₀ a in place of just a. Its first assignment
can now depend on h₀'s declaration.

## 93. Which copies must be used again?

Here is a different finite obstruction for
**all specifications**. It uses the syntax
of the given context and subject. Unlike §2
it does not inspect the products in the
typing proofs of the lambdas. The two tests
in this section and §94 are applied together.

Consider any infinite sequence of steps of
the following form on ordinarily sorted
requests. Select a written λx:A.b anywhere
in the current term. Take the next term to
be a reduct of P(b) in the scope of b, with
the appropriate terminal sort choice. In
particular this allows the listed requests
of §85. No change of the subject at the
beginning of a step is needed.

### What is present from the start?

Give every constructor in the starting term
and its context a distinct label. At **every**
variable occurrence attach a copy of its
declaration in scope, recursively, retaining
the original labels throughout. Include the
declarations of bound variables. This finite
tree need not be constructed. Finiteness follows
from the earlier positions in §79. Use fresh
bound names, tracking which variable a copy
refers to. A binder in a copied domain is
freshened separately.

In a step go down to the selected lambda,
discard it and continue with the body in this
representation. For P follow the function
of an application and the body of a lambda.
A lookup removes the variable and returns
its attached tree. A lambda becomes a Π
with the same label, retaining its domain
and continuing on its body. A sort or product
can give a new literal but contributes no
application or lambda from such a literal.
At an application keep the actual argument
while processing the operator. Take the
necessary head steps to the first product.
Consume that product and the application,
substituting the argument in the codomain.
Finally perform the chosen reductions from
P(b).

In this description there are exactly two
ways an existing application or lambda can
produce several copies.

* A beta step substitutes the argument in
  the lambda body.
* A projection substitutes the argument in
  the product body. The product may itself
  have come from a lambda in computing P.

For either operation replace every occurrence
of the parameter, including in attached
declarations, by a copy of the complete
argument tree. Drop the old declaration
attached at that occurrence. This gives
exactly the expanded tree of the instance.
Prove it by induction on the tree. At another
variable use the induction hypothesis on its
declaration. At a binder freshen and continue
on the domain and body. The inserted argument
cannot depend on binders which it crosses.
For a reduction of a domain perform the same
reduction in each already attached copy for
that binder. Process these copies separately.
No new copy is allocated just by looking up
a variable or entering a binder. This proves
the assertion also for reduction under
dependent binders. Counting only written
occurrences of a parameter would be unsafe.
For example in ★ use D(x)=(λv:e.e)x with x:e.
In Πy:D(x).y, the parameter x occurs once in
the syntax but also in y's attached declaration.

### The necessary cycles

A use of an application here means its
consumption in one of those two operations.
A use of a lambda for the argument below means
its selection at the **start** of a step.
Both consume the occurrence in question.

Infinitely many selected lambdas have one
original label l. Trace those occurrences back
through the copies. There are finitely many
original copies in the expanded tree. Since
each selected occurrence is consumed, infinitely
many copying operations must have split an
occurrence of label l into at least two copies
both with eventually selected descendants.
Indeed prune the trees of copies to the paths
to such selections. Finitely many branchings
of finite degree could only give finitely many
leaves. One application label i therefore
causes infinitely many of these splits. In
particular it is consumed infinitely often.

Repeat the same argument for the consumed
applications of label i. There is another
application label j responsible infinitely
often for splitting such an occurrence inside
its argument into copies **both used later**.
The labels can coincide. Draw j → i for this
event, and similarly i → l. Iterating backwards
on the finite set of application labels gives
a directed cycle of applications leading to l.
All these edges are required infinitely often
on this one sequence. Each split need only
have two used branches, even if many other
copies are discarded.

Also l must lie on a reachable cycle of
possible successive lambda selections.
Consequently a finite overestimate of both
graphs gives a sufficient test. There must
be a cycle of possible application copies
with a path to a reachable cyclic lambda.
It is not enough to see many calls with
the same type, nor even many substitutions
with equal arguments. The argument above
requires copying existing **occurrences**.
Existence of the two cycles alone does not
imply an infinite run, still less a trap.

## 94. Computing two finite graphs

Here are explicit overestimates. Use the
plans of §85 with P(b) ⊳ V in the general
case. Use the smaller test when one can
always list exactly P(b), as in §80 for
functional tables and for tables with a
rule on every input pair. In either case
start with the actual syntax, with a label
at each position, including each declaration.
Reuse no labels even at identical subterms.

### Positions and possible roots

Use the positive number i for the syntax at
position i, and −i for the result of computing
P there. Only constructor roots that can bind
matter. The initial possible roots are

* i at a written lambda or product i,
* −i at −i for a written lambda i. This root
  is the **product** returned by P.

A link x → y allows y in place of x. Propagate
possible roots backwards on links. Use two
kinds of flags. Mark −i to **compute** P at i.
Mark a signed position to **expose** a head
constructor. Propagate exposure forwards on
all links. Propagate computation forwards on
links to negative positions. Initially mark
the negative body position of every lambda
for computation. In the general test also mark
every positive application for exposure. In
the smaller test omit just this last instruction.

At a variable v declared at domain position
A, link −v → A. In the following rules feeding
an argument at position a to a binder j means
adding the links v → a and −v → −a for **all**
occurrences v bound by j. Record the consuming
application i as a possible site of copying.

1. At an application i with children f,a,
   if −i is marked for computation, mark −f
   for both computation and exposure. For
   each possible product root at −f, feed a
   to its binder. For a written product j
   link −i to its **positive** body position.
   For the product −j of a lambda j link −i
   to its **negative** body position.
2. At an application i with children f,a,
   if i is marked for exposure, mark f for
   exposure. For each possible lambda root
   j at f feed a to it and link i to its
   positive body position.

Iterate by union to stability. No negative
root denotes a lambda. A literal sort has
no relevant roots.

### The two graphs

For the first graph follow links and the
following child edges. An ordinary application,
product or lambda goes to both its children.
The product −i of a lambda goes to its positive
domain and negative body. In particular **do
not** follow a variable to its declaration
just to find lambdas in the subject. From
the starting term take all reachable positive
lambda labels as possible first selections.
The possible successors of a selected lambda
with body b are all positive lambda labels
reachable from −b. Keep the reachable labels
on cycles of this graph.

For the second graph use only positive
positions. From an application, lambda or
product go to both children. From a variable
go to its written declaration and to all
the arguments fed to its binder. For each
possible consuming application i, start
this traversal at its **argument**. Draw
an edge from i to every possible consuming
application and every retained lambda
reachable this way, including the argument
itself if applicable. Do not connect a
lambda to its successors in this second
graph. The test passes if no application
cycle in this graph reaches a retained
lambda.

### Why this bounds actual runs

Here are details behind the sign convention.
A surviving subject lambda comes from an
original lambda, with substitutions already
made for some of its variables. Its body
has not been processed by P on the way to
that selection. Processing that lambda by
P would turn it into a product. Head steps
and ⊳ do not reduce inside a surviving
lambda. The same holds for a surviving
argument on an application while computing
P on the operator. Products made by P can
enclose computed fields, but P never inserts
a computed type in the place of a written
argument. Both kinds of substitution insert
actual argument syntax.

Thus at the start of each step computation
is marked at −b. A variable still present
returns its declaration. If it was replaced,
both the subject and calculation on its
image have the links made by feeding.
A lambda calculation keeps the domain and
computes the body, already marked. At an
application calculation the operator has
both required flags. Follow its actual head
trace. Each step needs a lambda at the head
of the function child and is covered by
rule 2, including the links for substitution.
When the head product is reached, rule 1
records the projection. For a returned
product of a lambda it is P of the **open**
body that was computed before insertion.
The negative body link retains this option.
For instance P((λx:A.x) a) uses the link
for lookup at x to give A, irrespective of
the assignment of a. Taking only the answer
of a here would be wrong.

More formally one can trace an exposed root
by induction on the finite calculation.
At a substitution, the old path to a
surviving constructor is still allowed,
with a positive link where a variable has
been replaced. A calculation started later
inside the inserted term uses the negative
link too. At projection from a computed
product retain all choices in the earlier
calculation on its body. Apply these same
positive links to its output. There is no
need to rerun P on the substituted body.
A raw head contraction replaces a root
using the positive link of rule 2. If
exposure must continue, its flag propagates
to the replacement. The same proof works
for exposure below a product in ⊳, since
the general test allows rule 2 at **every**
raw application. A changed domain is a
shortening of the old domain. A later
lookup uses its original link, then these
same head and field choices. The smaller
test has no changes of domain. These
properties are preserved under further
substitution, since constructors and head
steps already followed survive filling the
free slots. This gives the first graph.

For the second graph the argument of a
consumed application comes from its original
argument and the supplied terms at its
variables. All labels in the expanded tree
of that argument are included. At a lookup
attachment follow the declaration edge.
At a substitution use the feed edge. Any
change inside a declaration uses existing
labels from those same sources, by §93.
This proves the inclusion by induction on
the operations. The actual split edges in
§93 are therefore present.

### Consequence for typing

For any Γ ⊢D m:T in an R-valid Γ, a pass gives
Γ ⊢R m:U for some T ↠ U. Choose the indicated
plans, using a final assignment join with T
if needed. If a plan has all its listed
requests provable in R whenever their contexts
are R-valid, its return is provable in R.
Induct on the plan. Get the exact domain
sort before extending a context. At a lambda
the extra listed request now has a valid
context and supplies its exact formation
premise. All other rules carry over, using
lookup in a valid context. Hence a failure
would give a failing listed request in a
valid context and so on forever, contrary to
the two graphs. One can order each finite
list to pick the first failing request.

In particular at a requested sort the answer
is exact. For the full historical judgment
also run the test on an ordinary sorting of
T when T is not a literal sort. If starting
with only ordinary validity, similarly test
the declarations in order. The graph test
uses these ordinary hypotheses. It neither
discovers an ordinary proof from the syntax
nor requires normalization.

## 95. Tests on the two cycles

[The finite calculation](../experiments/overnight-identity-r2/flow.py)
uses one node per original occurrence, plus a
node for each context binder. It does not
build the expanded tree of §93. In this
table a site is a possible consuming
application. Live sites reach a retained
lambda in the second graph. The last column
counts live sites on cycles of that graph.
A zero there is sufficient.

| Input and mode | Nodes | Reachable lambdas | Retained | Sites | Live | On cycles |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Short, general | 21 | 2 | 1 | 2 | 1 | 0 |
| Loop, smaller | 2431 | 156 | 0 | 65 | 0 | 0 |
| Loop, general | 2431 | 156 | 1 | 207 | 7 | 4 |
| Both, smaller | 2451 | 157 | 1 | 67 | 1 | 0 |
| First assignments of §82, smaller | 3063 | 174 | 6 | 96 | 9 | 7 |

Use ★, writing e for its sort. For the first
example take

    h : Πx:e.x
    T = Πk:((e→e)→e).k (λz:e.h e)
    m = λd:e.h T .

This is a valid open context. No inhabitant
of the declaration is required. The inner
body returns e, so T:e and m:e→T. In the
first graph the two inputs to h are both
available in the same codomain x. From the
inner lambda one can therefore see T and
the same lambda again. In the second graph
the outer call can pass this lambda. The
inner call passes only e. No application
cycle feeds the lambda. This is why the
second test matters even in normal syntax.

For Loop use λx:T₀.x with the
[Barthe–Coquand indices and frame of C018](../research/claims/C018.md#a-loop-with-a-visible-identity).
The type T₀:e has no normal form. Repeated
exposure gives the next frame with another
Tᵢ₊₁ in a product field, hence arbitrarily
long persistent product paths. Normalizing
T₀ would have to normalize all of these
frames by confluence. C018 shows that no
decoration can pass its accessibility test.
Here the smaller test succeeds. Allowing
arbitrary head work merely because an
application occurs inside T₀ introduces
both cycles in the larger graph. This
explains the exposure flags in §94.

For Both replace T in the short body by
T₀→T. The nonnormal input still passes even
though there is a reachable cycle of lambda
requests in the first graph. The script
checks positive R typings separately.

The last row uses T(a₀) of §82 with that
section's three declarations. This is a
negative control for a purported universal
argument by the smaller test. The actual
infinite sequence of first assignments
requires both cycles. Its R proofs use the
extra exit in §82. Thus neither finding a
cycle nor insisting that the graph be
acyclic can yet give the general decision.

## 96. Removing an avoidable cycle before the next request

The last row in §95 fails for a reason we know
how to remove. Here are two extensions of the
test. They choose reductions on **assignments
before listing them**. Leave the subject of the
starting question alone. In particular leave
the edges from the starting term to its lambda
occurrences unchanged.

### Reducing to a literal

Mark positive positions whose open code has
a certified reduction to a literal sort.
For example (λw:A.s) u with literal s works.
One may stop the search for **successor**
lambdas at such a positive position. Do not
stop the root calculations, the links for
feeding or the second graph. Do not stop at
the negative position of the same occurrence.
These two positions concern different terms.

Use the plan constructions of §§80 and 85.
At each introduction, just before listing V:q
with its ordinary proof, shorten V further.
One may replace subterms admitting a literal
sort as reduct by that literal. This is a
finite reduction. For example replace the
outermost such subterms in parallel. The
whole new V still has its **given** ordinary
sort by subject reduction. Reduce the plan
assignment accordingly and use the new V
in the product. Continue the construction
with this actual product. No formation
obligation is added inside the discarded
pieces.

Here are the details about continuing with
a changed answer. In the general case a
body still returns a type convertible to its
ordinary one. The comparison of §84 still
gives the next required ordinary sort, with
the bare literal case as in §85. At product
inputs reduce an assignment convertible to
a literal to that literal. At application
expose the operator's actual answer and
join the domains. In the smaller test, the
argument for using the returned body type
itself still works by uniqueness of sorts or
availability of all input pairs. In neither
case is it necessary for the next operator
to return exactly the answer it would have
given without these deletions.

For tracking positions follow these actual
operations in order. The proof of §93 applies
also when the return computations on inner
lambdas include intermediate reductions of
assignments. The projection still consumes
the written application and its operator's
product. Domain joins at application can
still be ignored. Treat each deletion to a
literal as a single operation with no output
labels. There is no need to trace the
reductions in the piece that disappears.
A literal has no lambda, no application and
no possible binder root, and any assignment
made at this literal is again a literal.
Thus the links of §94 suffice even if a
lambda still in the subject of a later
request has lost a piece inside its body.
The nondeleted original constructors, with
their actual arguments, are precisely the
ones to track.

For a marked positive position, substitution
preserves the given reduction. Any intervening
reduction of the resulting term still permits
reduction to the same literal by confluence.
When that position denotes a piece of the
listed assignment there is therefore no
lambda to select inside it after deletion.
Root links through a variable replaced by an
argument, or through a contracted application
to its body, represent instances or reducts
of the same whole piece. A projection *out*
of a product uses a separate negative link
to the projected body. The test never removes
those links when computing possible returns.

One can use this argument at the root alone.
One can also follow the two fields of visible
products recursively, stopping this privilege
when entering an unprocessed lambda or the
children of a raw application. For this
intermediate test, propagate the privilege on
negative links, across a returned product
and at positive variable links. At the first
unmarked raw application or lambda on a path
use all the original child and root links of
§94 without further pruning. Both versions
are weaker than using the test everywhere.

### Allowing a lambda-free reduct

Here is another extension. Require the
**general** flags of §94, and add one rule.
In rule 2, whenever i can contract a lambda
with body b, also link −i → −b. This allows
a later assignment calculation to start in
the contractum. Propagate all the original
flags, including computation, to closure.

This graph allows arbitrary intermediate
beta reductions of assignments, including
under surviving lambdas. To check the extra
case, track a positive position and the
corresponding negative position together.
At substitution the two feed links already
give the two choices at an inserted image.
At a head contraction the positive link
selects the body and the new negative link
allows P of the body with the supplied
variable in it. A reduction inside a
constructor uses these same links on its
children. The original product projection
rule is still needed. It permits computing
on the body **before** substitution as well.
Induction over the finite operations now
gives both graph inclusions. In particular
a contraction in a surviving lambda cannot
silently change a later operator path
without the new link.

Mark any positive position at which the
open term has a lambda-free reduct with no
free variables to be supplied. A closed
lambda-free product suffices. More generally
it is enough that every instance allowed at
that position have some lambda-free reduct.
Use a proof of this property, not failure to
find a lambda. Confluence preserves it on
further reducts, since reducing lambda-free
syntax cannot introduce a lambda.

Before each listing replace the outermost
subterms that have lambda-free reducts by
such reducts. This existence argument needs
no decision procedure. The same plan and
ordinary sorting proof as above work. Every
surviving lambda in the resulting assignment
has only ancestors that **lack** a lambda-free
reduct. Indeed an ancestor with one would
have qualified already before the replacement.
On tracing such a lambda from the result of
the calculation by the first graph, no positive
position satisfying the marking condition
is needed. A positive root can undergo
substitution and reduction as explained
above. Entering a child in the surviving
syntax requires the corresponding ancestor.
A beta step eliminating an ancestor uses
the root link for that same whole reduct.
When its result is later used as operator of
a projection, trace from the link to the
projected field, without deleting anything
in the computation of possible binders.
In particular do not suppress the transfer
of a future argument into a lambda-free
product merely because that product itself
contains no lambda.

This proves the two tests as sufficient
conditions. The second test permits more
deletions and uses a larger approximation.
There is no general comparison of the two
pass sets here.

## 97. Which deletions work on the infinite example?

For §82 in ★ I get the following results. The
columns have the meanings in §95. Only the
listed returns can be shortened. Even at a
new request the plan has to type the exact
term it receives.

| Mode on T(a₀) | Nodes | Reachable lambdas | Retained | Sites | Live | On cycles |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| First assignments | 3063 | 174 | 6 | 96 | 9 | 7 |
| Literal at the root | 3063 | 172 | 3 | 96 | 9 | 7 |
| Literal through product fields | 3063 | 126 | 0 | 96 | 0 | 0 |
| Literal anywhere | 3063 | 126 | 0 | 96 | 0 | 0 |
| Lambda-free, enlarged graph | 3063 | 177 | 0 | 250 | 0 | 0 |

Here the literal test only marks a displayed
application of a constant lambda with literal
body. In particular it marks the T in each
declaration. The abstract calculation for a
prefix under an abstraction can return a
product with T **inside** it. Stopping at the
root leaves spurious cycles through these
abstractions. The earlier hand proof did not
need an actual infinite run of those choices.

### A control with no literal exit

Use R₀=e→e as the new return. In the definitions
of §82 replace the following expressions, keeping
U, σ, J, Ω and the operations on c and h.

    E x  = Πp:P U.σ x p → (p (d x) → R₀) → R₀
    Δ    = λx:U.E x → R₀
    T(b) = (λw:e.R₀) (Πk:((e→R₀)→e).k (λd₀:e.b)) .

In K give f type E x→R₀. In C give l type
p Ω→R₀. Use the displayed E, Δ and T throughout
the three declarations. In particular there is
no change to the predicate constructor P in the
definitions of U or J.

The first three returns (104) persist at every
index. For the typings, the argument to c after
Δ and y must now have type convertible to
Δ(d x)→R₀. As Δ(d x) reduces to E(d x)→R₀,
the K prefix gives this same type by the
contraction T → R₀. At C, h Ω h⁺:p Ω still
gives l its argument. At K, f c now returns
R₀. Each dummy lambda in T can use e→R₀. The
inductive products for cᵢ and hᵢ of §82 change
p⁽ⁱ⁾ Ω→e to p⁽ⁱ⁾ Ω→R₀ and use the new E, Δ
and T. The checks under the successive pluses
are the same domain equalities since R₀ is
closed. In the resulting three calls fᵢ has
type convertible to E Xᵢ→R₀, lᵢ to
Δ⁽ⁱ⁾ Ω→R₀. This verifies the same R joins
and leaves each T in the first assignment.
Reducing just that return to R₀ gives the exit.
No T can reduce to a literal because R₀ is
a normal product.

| Mode on the new T(a₀) | Nodes | Reachable lambdas | Retained | Sites | Live | On cycles |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Literal anywhere, general | 3113 | 185 | 6 | 250 | 13 | 10 |
| Lambda-free, enlarged graph | 3113 | 177 | 0 | 250 | 0 | 0 |

[The graph calculation](../experiments/overnight-identity-r2/flow.py)
only uses constant lambdas returning a tree of
products and sorts as additional certificates.
[The separate term check](../experiments/overnight-identity-r2/continuation.py)
tests each version through three stages, with
nine exact first returns and nine one-step
exits per version. This use of the graph deals with
both controls. No proof that every ordinary
derivation can be made to pass is known.

## 98. Which lambda can survive an open reduction?

One can remove an edge even when **every**
reduct still contains a lambda. The test
works in an arbitrary specification. Use
the enlarged links of §96 and all raw
application exposure flags. Keep the
application graph, the initial lambda
choices and all the feed links. Replace
only the calculation of successors of a
selected lambda.

Label lambda occurrences as in §93. For
a positive position i choose any finite
reduction of its **open** code to Rᵢ.
Zero steps are allowed. Preserve labels
on the remaining lambdas. Write L(Rᵢ)
for the set of their labels and FV(Rᵢ)
for the set of free variables, including
ones in annotations. Index free variables
by their original binders. Compute the
**least** sets satisfying

    Dᵢ ⊇ L(Rᵢ)
    Dᵢ ⊇ Dₐ   for x ∈ FV(Rᵢ) and a fed to the binder of x.     (105)

The second line is for every possible
application site, with a its positive
argument position. A context variable
has no incoming argument. This finite
calculation uses unions from empty sets,
even on cycles. A supplied variable here
contributes its possible *subject* labels.
If instead one needs its assignment, the
negative links of §94 still apply.

From −b at a selected lambda follow
negative links and the children of
returned products as in §94. At the
**first positive position** i on each
path, take Dᵢ as possible lambda labels
and go no further on that path. Use the
resulting first graph with the same
two-cycle test. If it passes the R
conclusion of §94 holds.

### Proof of the bound

Raw beta reduction with lambda labels
is confluent. For example encode a label
in the annotation of the lambda by
an extra product with a fresh tag sort
as domain, shifting the original annotation
under its unused binder. Beta contraction
still discards the whole annotation. A
reduction of encoded syntax preserves the
encoding and projects to a labelled
reduction. This proves the claim by raw
confluence. Equivalently the parallel
reduction proof carries the labels.
Reduction cannot introduce a new lambda
label.

Consider a raw piece supplied by position
i in the calculation of a return. Its
term is a reduct of the open term at i
filled by earlier argument pieces and
retained variables. In particular this
holds at the first positive link above.
Here are details to clarify the recursion
on these representations.

* At a lookup take the code of the
  declaration with the previous supplies.
  A field shortened by reduction can be
  represented by the same code with the
  additional reduction. An annotation
  of a lambda turned into a product still
  uses its positive domain code.
* The surviving raw constructors retain
  their original children up to substitution
  and reduction. For contraction or projection
  this follows by tracing the actual binder,
  not the outer application tag. A lambda or
  written product still present has fields
  from its original positions. Give the
  binder its argument, whose code is the
  argument position of the consuming
  application with its own supplies. This
  feed is included by §96. A product made
  in computing P uses the returned body
  instead. Its negative link allows us to
  follow that calculation before filling
  the variable.
* A later substitution acts also in older
  pieces. Compose it into their environments,
  retaining previous reductions by stability
  under substitution. An inserted argument
  does not itself receive that substitution.
  The resulting tree is finite. For example
  a slot earlier filled by the bare variable
  x can retain that occurrence with a new
  supply at x. This operation does not
  require any new feed pair.

In this representation a returned product
made by P can be treated field by field.
A written product, even after a reduction
inside its body, can also be treated as
one raw piece. After a first positive link
the operations on the **whole** piece are
substitutions and raw reductions. On a
projection out of it use the link to the
appropriate body instead. These are exactly
the distinctions needed in using (105).
In particular there is no claim that P
commutes with arbitrary substitution.

For a raw piece at i with environment ρ,
reduce the unshortened instance to Rᵢρ.
Induct on its finite environment tree.
For each free variable in Rᵢ with an
argument at a, its supplied term has a
reduct with lambda labels in Dₐ. Use
these reductions in all copies. A retained
variable contributes none. By (105) the
result uses only Dᵢ. Join with the actual
reduct of the instance by labelled
confluence. Further reductions preserve
the upper bound. This proves the assertion
for the current piece without induction on
the static graph. In particular the **least**
solution of (105) suffices.

At each lambda, after meeting the ordinary
sort premise of its return, take these
further reductions before recording it.
One may join finitely many choices if
necessary. Reduction in a domain changes
the declaration of the bound variable,
but its occurrences in the other field
stay variables. Ordinary subject reduction
retains the sort of the whole product.
Using these choices for every inner lambda
is legitimate by the enlarged links of
§96. Every possible selected lambda of
the next request therefore has a label in
the stated successor set. All contractions
still obey the application bound of §93.
This proves the test.

One may even take a single Rᵢ minimizing
both free variables and lambda labels
simultaneously. For each individually
removable name or label take a reduct
omitting it and join these finitely many
choices. As in §83 further reduction cannot
bring it back. Existence of these choices
is not an algorithm for finding them. The
test above needs only the reductions given
to it.

## 99. An exit that keeps a lambda

Keep the change of §97, now with

    R₀ = Πk:((e→e)→e).k (λz:e.z) .

This closed normal product has R sort e
and contains a lambda. The proof there
applies unchanged. Only closedness, the
sort of R₀ and its use at each return
were needed. Every T(b) reduces to R₀.
No reduct of T(b) is lambda-free. Otherwise
confluence would give a lambda-free R₀.
There is again an infinite run on first
assignments, with an R exit at every stage.

| Mode | Nodes | Reachable lambdas | Retained | Sites | Live | On cycles |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Lambda-free as in §97 | 3313 | 208 | 6 | 250 | 13 | 10 |
| Open reductions (105) | 3313 | 190 | 0 | 250 | 0 | 0 |

[The check](../experiments/overnight-identity-r2/flow.py)
builds witnesses for (105) from the
children up. At a syntactic application
of a lambda remove the redex if the
reduced body no longer uses its variable.
Otherwise retain the application with the
chosen child reductions. The terms T in
the declarations lose their arguments
but keep the lambda in the return.
This removes the false dependencies on
the dummy lambdas in the discarded pieces.
[The R checks](../experiments/overnight-identity-r2/continuation.py)
again test three stages.

**Control on the free variables.** Take

    h : ΠX:e.(λw:e.X)e       m = λs:e.h R₀ .

The open erasure leaves X, with no lambda
in that open syntax. The actual instance
reduces to R₀. Its lambda is unavoidable
in *every* plan entry at this introduction.
Indeed every assignment of h R₀ reduces
from (λw:e.R₀)e, and all its reducts still
contain that lambda. The script checks
that (105) retains precisely the label
inside the supplied R₀. Dropping the
second line of (105) would give a false
bound.

This isolates the difficulty in §7 more
precisely. If a variable disappears from
an open return, its supplied term contributes
nothing by that route to the next selection.
A different occurrence can still contribute
a lambda with the same label. The test also
allows a hidden application of a supplied
function to consume an argument in the
type. Such a call can make the result
more specific than the separate sets in
(105).

## 100. Reading the exact product from a fresh variable

16 December 2026. In an arbitrary specification,
let Γ be R-valid and z fresh for Γ,m,A. Then

    Γ,z:A ⊢R m z : T
    implies
    Γ ⊢R m : Πz:A′.T     for some A ↠ A′.              (106)

The codomain is **the given T**, possibly dependent.
If A is normal we get A itself. No sorting of T
or of the resulting product is assumed.

Invert the application. We have m:Πy:A′.V and
z:A′ in the extension, and V[z/y] ↠ T. The variable
gives A ↠ A′. Neither A′ nor Πy:A′.V uses the external
z. Indeed R assignments only use variables of the
subject and their preceding declarations, transitively.
Prove this by induction on R. Application substitutes
the unchanged operand and reduction introduces no
variables. At an introduction use the body induction
under the annotation. Drop z by
[strengthening](../formal/FrontierResearch/Thin.lean#L116-L131).
Rename y to z and reduce just the codomain.

**One exact equivalence.** Fix a literal r with Γ ⊢R r:c.
Then λz:r.m z has an R typing iff m has an R
assignment Πz:r.T **which itself has an R sort**.
Use (106) on the body in the introduction rule
for necessity. For sufficiency weaken, apply to z
and introduce. More precisely any R assignment of
the displayed lambda is itself an R assignment of m.
After reading the introduction assignment, follow
the trailing reductions. This works without an
inhabitant of r. Compare the specialized tests of
[C058](../research/claims/C058.md) and
[C068](../research/claims/C068.md).

I tested (106) and its literal instance in Lean
4.33.1 on stdin with the existing
[Thin](../formal/FrontierResearch/Thin.lean) import at
[d5ffc42](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3).
The test used agreement under two renamings as
in Thin, then its drop theorem. `Fresh100.back`
and `Fresh100.literal` both checked with
`propext` and `Quot.sound`. These names were local
to the test. The following lifting theorem is an
ordinary proof only.

## 101. Restoring a missing product rule using a fresh variable

Here is a conditional extension of the lifting
argument of [C015](../research/claims/C015.md).
It applies to the hidden products of §89 even
when exact restoration of the unmodified one-sort
derivation fails. The condition involves **beta
typing after inserting some applications**. It
cannot always be met, even with normal inputs.

Use exactly the table of §89 over the one-sort
base e. Call it P. The conclusions below concern
the historical rules only. Write | | for collapse
of all sort names to ★. We compare original P
syntax with a copy in which a mark at u stands for

    λz:r.u z              with z fresh.                (107)

Use the original u when removing the mark, including
recursively inside u. Use the displayed syntax, with
any interior marks also expanded, when taking the copy.
Finally collapse the copy to ★. Write m⁺ for this
one-sort expression with the chosen marks. No eta
equation is available in either system.

Require these conditions on the marked subject
and declarations in their **original** contexts,
including local binders.

1. At each mark the original u has an ordinary
   assignment Πz:r.N for some N.
2. Under every written λt:d the body in the copy
   starts with a lambda. A mark on the body suffices.
   A body already starting with a lambda needs none.

**Lifting theorem.** For every R-valid Γ of P and
every such marking, if

    Γ ⊢D m:T       and       Γ⁺ ⊢R★ m⁺:U ,

then Γ ⊢R m:V for some V ≡ T with a marking
satisfying the same conditions and V⁺ = U.
In particular any requested literal sort is
recovered exactly if U is ★. In general joining
V to T gives an R assignment below T. If EP
holds in ★, an ordinary one-sort typing of
the copy suffices for that last conclusion.
For full historical EP on an instance apply
the test also to the ordinary sorting of its
target when that premise is needed. For ordinary
contexts one can test declarations in order.

### Three facts about this table

* The only terms with D sort c and α are r and d
  respectively. Use §89 to rule out applications.
  A variable with such an assignment would require
  its declaration to reduce to the terminal sort,
  giving that sort an axiom. Sorts and products
  follow by inspecting the table. Similarly the
  terms of D sort q are exactly the products Πz:r.N
  with N of sort e under z:r. Every one also has
  sort p. In particular condition 2 can always
  be met locally by (107), using product formation
  at the original introduction over d.
* If a sorted annotation converts to d or r, it
  is that very literal. Reduce to the literal,
  keep its sort by ordinary subject reduction and
  use the previous fact. A term admitting an ordinary
  assignment Πz:r.N has **every** ordinary assignment
  convertible to a product with domain r. This
  follows from the ordinary comparison of
  [C049](../formal/FrontierResearch/PairedSort.lean#L78-L159).
  The alternatives are convertible assignments,
  two final sorts, or products with the same domain
  up to conversion. The sort alternative cannot
  meet a product. Product injectivity and the
  literal argument apply in the third alternative.
  Ordinary correctness and subject reduction give
  an actual sorted product by taking a common reduct
  with the product representative.
* Suppose Γ ⊢D Πx:A.B:s, Γ,x:A ⊢D b:E and B ≡ E.
  Then Πx:A.E has an ordinary sort **if A differs
  from d or E starts with a product**. Indeed take
  the formation rule with inputs i,j. If E is a
  literal sort, B reduces to it and we retain j.
  Otherwise E has a sort k. By
  [Joint](../research/claims/C026.md) the only
  possible distinct j,k are p,q in either order.
  This follows by induction on Joint, since c
  only pairs with c and the two rules starting
  with c have second input e. If j=p and k=q
  we can keep p. If j=q and k=p the domain
  has sort α and must be d. Here a visible E
  formed at p also forms at q by the identical
  input pair. This proves the assertion.

### Reduction of a copy

We use the following precise direction. Given an
ordinarily typed original with the two conditions,
**any** reduction of its one-sort copy gives a copy
of an original reduct with the two conditions.
Allow zero original steps. For a root contraction
of a written lambda substitute the marked argument
in the marked body. On originals use ordinary
application generation, product injectivity and
conversion to the written annotation to justify
the substitution. The typings in condition 1
transport by the same substitution. No previously
different annotation can become d. Otherwise the
old annotation after substitution has sort α and
so already had that sort before substitution.
It was d. The same argument works under context
conversion or reduction of an annotation.

A contraction applying (107) to a further argument
removes just the mark. Inside (107) the application
u z can contract if the copy of u starts with a
lambda. If this is another mark, keep just one.
If it is a written lambda, its original domain
is literally r by the second fact above. Thus the
contracted expression under the fresh binder gives
that same lambda up to renaming. The domain r
itself cannot carry a mark. In both cases the
outer constructor is still a lambda. The other
steps descend inside the original pieces, using
ordinary subject reduction for the conditions at
enclosing marks. No step can break condition 2,
since a lambda root stays a lambda. This proves
the assertion by induction. It covers steps
exposed only after substitution. Compare the
related use of a fresh variable in the
[mask of C099](../formal/FrontierResearch/FreshAppliedMask.lean#L24-L40).

### Lifting an R proof

Use induction on the one-sort R proof as in
[C015](../formal/FrontierResearch/Reflection.lean#L54-L130).
Allow a lookup-preserving variable map into the
copies of the actual declarations of an R-valid
target. Require the subject after that renaming
to be the given copy. Keep separately the domain
induction at products. Weakening simply restricts
the map. This avoids any inverse weakening of
ordinary proofs or marks. At a last assignment
reduction apply the preceding reduction lemma to
the returned assignment. By ordinary correctness
it is either sorted or a bare literal, where no
step is possible.

Axioms, variables and products use the ordinary
choices, the copied declarations and the two
exact sort inductions, respectively. At application
lift the function and argument. The lifted operator
assignment is a product, since a mark has a lambda
root. The two domains convert by the ordinary
application premises. Join just these domains
and leave the operator codomain alone. It receives
the unchanged argument with its marks. Ordinary
typing of this substitution follows by conversion
to the pre-join domain, which is ordinarily sorted.
Thus both conditions hold on the assigned instance,
as in the reduction lemma. Its copy is the exact
one-sort result.

At a written lambda use the saved domain induction
to get a valid extension at its written annotation.
Lift the body at the ordinary introduction codomain
B and obtain E ≡ B. When the domain is d, the
one-sort body starts with a lambda. Its R assignment
must be a product, even after final reductions.
Hence E starts with a product. The third fact
above now supplies ordinary formation of Πx:A.E
in **all** cases. Its copy is precisely the product
of the one-sort introduction. The induction on
that premise restores its R sorting, so we can
introduce at this assignment.

Finally suppose the one-sort introduction is
the outside of a mark at u. By condition 1 and
the second fact take u:Πz:r.N in D with that
product convertible to the required assignment.
Extend at r using r:c. Apply the body induction
to the original u z:N with the marks of u, in
this extension. Get T ≡ N whose copy is the
actual one-sort codomain. By (106) get u:Πz:r.T
in R with exactly the required copy. The product
itself adds no lambda, and the codomain retains
both conditions. This closes the induction.

## 102. When does the marked term still type?

Use the uniform choice of inserting (107) on
every λt:d body, even when the body is a lambda.
In this section write + for this choice. Ordinary
P typing Γ ⊢D m:T gives Γ⁺ ⊢D★ m⁺:T⁺ **provided
the two types in every conversion in the given
derivation still convert after +**.

Indeed + commutes with weakening and with typed
substitution on sorted expressions by the
annotation argument in §101. This proves the
application case. At a lambda over d the ordinary
codomain has to be Πz:r.N, so applying the body
to the fresh variable and abstracting it gives
exactly the translated codomain in D★. All other
rules are direct. This is a sufficient test on
one finite ordinary proof.

For example it suffices that the chosen beta
joins of the types use a contraction

    (λt:d.b) v → b[v/t]

only with at least one further argument or with
b[v/t] already a lambda. In the first case
the wrapper applied to the next argument contracts.
In the second it contracts inside to the translated
lambda up to renaming. All other steps commute
with + using typed substitution. The joins start
at sorted types or bare literals by ordinary
correctness, so the subterms used in the argument
have ordinary generation premises. These conditions
also allow arbitrarily long delays to a first
product elsewhere.

Thus, assuming historical EP for ★, if historical
EP fails in P, **every** ordinary proof of some
failed literal-sort judgment must have at least
one comparison whose + images do not convert.
Indeed a failure gives a failed ordinary sorting
in an R-valid context by [C081](../research/claims/C081.md).
Apply §101 and the preceding implication at
that sorting. In each choice of joins for such
a comparison at least one contraction over d
has no further argument and leaves a non-lambda.
This is necessary, far from sufficient.

### Checking the hidden product

Use the terms of §§89–90 in P with no d in
the original data or context. Choose the fresh
variables to avoid capture. In B(u) the change
is exactly

    λt:d.h j   ↦   λt:★.λs:★.|h j| s .

All other terms there are simply collapsed.
The comparison C ≡ W survives. In particular
there is a D★ proof even without assuming EP,
by using the common product |P| of §89 as a
reduct of the assignment of |h j| and converting
to |W|. Here |P| denotes the product, not the
table. The same reasoning works through any
finite chain of §91. Mark the earlier B's in
the next W, H and j as well. The joins used
in the chain expose products, substitute and
reduce the calls at M. They never need to
contract a lambda annotated by d. The bodies
at d are passed as arguments to variables.

Without the added application, |h j| can keep
the assignment |C|, and λt:★.|h j| has R★
type ★→|C| using the R★ sorting of |C|.
No original assignment of λt:d.h j has this
image. It must have a product inside the outer
product by the only allowed formation and the
description of q in §101. In particular ordinary
exact erasure lifting fails here.

For the closed base inputs over ★ in §90 the
following three tests are equivalent **per input**.

* The original B(u) has R sort e in P.
* The marked B(u)⁺ has R★ sort ★.
* Some reduct of b(i) has R★ sort ★.

The middle implies the first by §101. The first
implies the third by §90. Conversely form the
product with domain ★ and the successful reduct
as body. The assignment |C| of |h j| reduces
to this product. Use (106)'s lambda equivalence
and weaken under t. Abstract over t using the
same product sorting, join the argument domains
at the call to k and form the outer product.
Thus over these inputs the unmarked one-sort
sorting is automatic, while the marked one
still tests historical EP in ★.

### A normal obstruction to adding the marks

Here is a limit **even if one can choose extra
marks anywhere** subject to §101. Work in P and set

    W = Πs:r.e       L = e→p       j = λx:e.W
    h : Πf:L.f e
    G : ΠX:p.X→e
    F : Πf:L.G (f e) (h f)
    y : d
    K : ΠZ:(d→W).G W (Z y)→e
    m = K (λt:d.h j) (F j) .

The declarations are in order. Everything displayed
is normal, with context R-valid. W has both sorts
p,q. For G use (p,e,e) on the inner arrow. For
F use h f:f e with f e:p. For K use W:q to form
d→W. In the original system m has R sort e.
Lower h j from j e to W before the introduction
over d. At the last application join

    G W ((λt:d.h j) y)    and    G (j e) (h j)

at G W (h j). This uses an unaccompanied contraction
at d, with a neutral result.

There is **no** marking of this subject and
context satisfying §101 for which the one-sort
copy has even an ordinary typing. Before collapse
the only positions where (107) is allowed are
h j in the argument and Z y in the declaration
of K. Indeed all other function-typed expressions
have domains different from r up to conversion,
and h f in F has only assignments convertible
to the neutral f e. This inspection uses the
open local contexts. The body h j must be marked.
Repeating a mark reduces to a single mark.
The optional marking at Z y has the same effect
after substitution as the compulsory one alone.

Consequently the two one-sort types at the last
application have distinct normal forms. With bars
suppressed, the varying arguments of G W are

    λs:★.h j s       and       h j .

The first stays a lambda and the second stays
neutral. One-sort uniqueness and generation
exclude a different choice of types for the
application. Even reducing the original subject
and declarations first cannot change this example.
It is a counterexample **to the marking strategy**.
There is a direct R proof of the original judgment.

[The checks](../experiments/overnight-identity-r2/probes.py)
exercise the positive chain, the unmarked return,
the join in P and the two unequal marked normal
forms with and without a second mark. Absence
of a typing uses the preceding proof, not an
unsuccessful search.

## 103. A fixed term where one must open a product and eventually stop

**Result.** One closed R-sorted term in the seven-sort
table of §89 has the following property. Follow a
particular introduction in every finite R proof.
Its assigned body type **must expose a hidden
product**. If the proof also exposes the next
available product in the codomain, we are at the
same question at the next index. This holds even
after arbitrary reductions of the starting term.
Every finite proof must stop before taking that
second exposure somewhere along the resulting path.
For each positive n there is a proof stopping exactly
at the nth such decision. No bound on n occurs
in the input. In §91 the input grew with n.

In particular a demand to keep exposing all
available product heads down the fields is too
strong, even locally at these introductions. This
is an example **with** historical postponement on
the tested judgment. It rules out an inference
from an infinite succession of necessary openings
*conditional on one further reduction* to an
unavoidable trap.

### The fixed data

Use §89 over the one-sort base e, including d:α
and r:c. For any Z write [Z] = Πs:r.Z with s
unused. Work under the single normal declaration

    K : ΠX:e.Πv:X.Πj:(X→p).j v .

This has R sort e. The last formation uses (e,p,e).
For A,f,v define

    z = f v               j = λs:A.[f s]       b = K A v j
    M(A,f,v) = Πk:((Πt:d.[z])→e). k (λt:d.b) .

Whenever A:e, f at a type convertible to A→e
and v at a type convertible to A are available
in R, we have

    z:e       j:A→p       b:j v       j v:p       [z]:q
    M(A,f,v):e                                            (108)

in R. Join just the domains in the applications.
The result of applying f can be lowered to e.
Use p inside j, then open j v to [z] for the
introduction at d. The last two formations in
M use (e,e,e). In particular no typing of an
arbitrary reduct of z is needed.

### What every proof must do

Let q have no outgoing axiom, in **any** table.
For any A,f,v and any reduct b′ of b, every
assignment T of b′ in R with T:q in D satisfies

    [f v] ↠ T .                                           (109)

Use the indicated declaration of K in the actual
scope, with arbitrary extra variables allowed.
The variable head persists. Project down its
three written products. Reductions in the arguments
lift to the corresponding substitutions, so
j v ↠ T. Apply the opening lemma of §89. This
proves (109). It also works for plans since
lookup, projection and assignment reduction
are the only operations on this spine.

The R version of (109) checked on stdin in Lean
4.33.1 using [Pair](../formal/FrontierResearch/Pair.lean#L17-L47),
[Root](../formal/FrontierResearch/Root.lean#L16-L50)
and [Spines](../formal/FrontierResearch/Spines.lean#L96-L109)
as imported at
[d5ffc42](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3).
The local theorem `Hidden103.needsOpening`
used `propext` and `Quot.sound`. Its hypotheses
were the terminal condition on q, the lookup,
the reduction, the R assignment and its D
sorting. There was no assumption on the
normalization or typing of A,f,v.

Return to the seven-sort table. In **any** reduct
of M the body still has the form k (λt:d.b′).
Even if the annotation of k has reduced, any
R proof or plan of the sorting must visit this
introduction. The only rule with first input α
requires sorting the assigned body type at q.
Hence it must ask for [Z]:q with z ↠ Z by (109).
Formation forces Z:e under the extra binders.
The new sort request has those binders in scope.
No R context conversion has been used.

## 104. Returning to that question without more declarations

The mechanism uses the
[Barthe–Coquand construction in C018](../research/claims/C018.md#a-loop-with-a-visible-identity)
with **different result types and step**. Use U,
τ, σ, the two plus operations and S of §82.
Write δ x = τ (σ x) for the shift called d x
there, to distinguish it from the sort d. Thus

    P X = X→e         σ x = x U τ        y⁺ = λw:U.y (δ w)
    S c = λa:P U.c (a⁺).

Use fresh letters a for predicates and s,t for
local binders. The new definitions are

    J(a) = Πx:U.σ x a → a x → e
    Ω    = τ (λa:P U.J(a))
    E(x) = Πa:P U.σ x a → a (δ x) → e
    Δ    = λx:U.E(x)

    C = λa:P U.λh:J(a).λv:a Ω. M(a Ω, h Ω h⁺, v)
    H = λx:U.λy:σ x Δ.λc:E(x). c Δ y (S c) .

Only C uses K. Both C and H are **lambdas**.
In §82 C and H were variables and shortening
the answer could drop the entire next frame.
Here start with X₀=Ω, p₀=Δ, c₀=C, h₀=H and set

    Xᵢ₊₁ = δ Xᵢ      pᵢ₊₁ = pᵢ⁺      cᵢ₊₁ = S cᵢ     hᵢ₊₁ = hᵢ⁺
    Aᵢ = pᵢ Ω        fᵢ = hᵢ Ω hᵢ₊₁   vᵢ = cᵢ₊₁
    zᵢ = fᵢ vᵢ       Mᵢ = M(Aᵢ,fᵢ,vᵢ)
    aᵢ = cᵢ Δ hᵢ vᵢ .

### Typing the data

The usual computations give

    σ (δ x) a ↠ σ x (a⁺)        σ Ω a ↠ J(a⁺).

Use the elementary R typings of U, τ, σ and
the shift from §82. In particular J(a), E(x)
have sort e in their indicated contexts, Ω:U
and Δ:P U. For h:J(a) the term h⁺ has an
R assignment convertible to J(a⁺). Apply h
at δ w and abstract w. Its open result type
σ (δ w) a → a (δ w) → e sorts directly at e.
Thus h Ω h⁺ fits a Ω → e, and (108) gives

    C : Πa:P U.J(a) → a Ω → e .

For c:E(x) the term S c has an R assignment
convertible to E(δ x). Use c at a⁺. The two
domains of its return are σ x (a⁺) and
a⁺ (δ x), convertible to σ (δ x) a and
a (δ (δ x)). These written types sort in R,
including before conversion. Apply c at Δ
and y, then use S c by joining domains.
This gives H:J(Δ).

For all i take R assignments of hᵢ and cᵢ
respectively of the following forms, writing
a⁽ⁱ⁾ for the ith plus and δⁱ for the ith shift.

    Πx:U.σ (δⁱ x) Δ → Δ (δⁱ x) → e
    Πa:P U.J(a⁽ⁱ⁾) → a⁽ⁱ⁾ Ω → e .

The bases were just proved. In each step
apply respectively to δ x and a⁺ and
reabstract. The exact formation proofs are
the original ones instantiated at the shift
or plus by R substitution. The first assignment
converts to J(pᵢ), the second at index i+1
converts to E(Xᵢ), by the two computations.
In particular vᵢ fits Aᵢ and hᵢ₊₁ fits
σ Ω pᵢ. Hence zᵢ:e, aᵢ:e and Mᵢ:e in R
by the same domain joins and (108). This
also explains the extra argument v in C.
It is used in the domain of k and in the
assignment of the other argument to k.

### The exact first products

On written syntax we have

    zᵢ ⇀* aᵢ₊₁ ⇀* Mᵢ₊₁ .                                (110)

In the first part the i shifted lambdas of hᵢ
feed Xᵢ to H. H receives hᵢ₊₁ and cᵢ₊₁.
The last two formals of H occur in its body
and its first formal does not. This takes i+3
steps. In the second part the i+1 shifts on C
feed pᵢ₊₁ to C, which receives hᵢ₊₁ and cᵢ₊₂.
This takes i+4 steps. Until the last step the
terms are applications. Hence the **first**
head product is exactly as stated, with no
reductions in the still suspended operands.

By [first-product factorization](../formal/FrontierResearch/TwinStream.lean#L41-L49)
every product reduct of zᵢ is a reduct of Mᵢ₊₁.
In particular there is no normal form of Mᵢ.
A normal form would have to normalize zᵢ in
the annotation of k. This would require a
strictly smaller normal form of Mᵢ₊₁, and so
on. The same holds for zᵢ. The example uses
no equation between different indices.

### Finite proofs and a failed strategy

Start at ΠK:(the declaration of §103).M₀
of R sort e, or at any reduct with a proposed
R proof. Invert the outer product. Apply §103
at the indicated lambda of the residual M₀.
At index i the proof contains the q sorting
of [Z] with zᵢ ↠ Z. If Z is a product, (110)
puts the sorting of Z at precisely the next
instance, allowing all reductions of that
instance. Follow this branch of the proof.
Each passage enters a proper premise, including
the product proof of the introduction. One
can strip final weakenings along the path,
tracking the omitted variables by shifts.
Equivalently, carry a renaming to the displayed
scope as in §101 and restrict it when following
a weakening. The actual subproof strictly
decreases. Thus **some Z is not a product**.
It still reduces to a product, by confluence
with (110).

Conversely one may take [Mᵢ₊₁] in the introduction
in Mᵢ. Reduce the body assignment through [zᵢ]
by (110), use the sorting of Mᵢ₊₁ weakened past
the fresh declarations, and match the argument
of k by reducing its assigned domain. For the
last decision choose [zᵢ] itself and use the
ordinary R proof in (108). This constructs the
proof with any specified positive stopping index
when decisions are counted starting at one.
All the required calls use the same declaration
of K. The case of a literal requested sort
covers both historical endings.

Consequently there is no finite proof under
the policy that **at these introductions alone**
one must expose the head of the second field
of the assigned product whenever it can become
a product. Indeed in every reduction cone
of a possible q entry there is a further
entry with that second product visible, by
confluence and ordinary subject reduction.
This is a cofinal restriction on the plans
one is willing to follow. Meeting all plans
with this restriction does not meet all
[C081](../research/claims/C081.md) plans.

[The finite check](../experiments/overnight-identity-r2/repeated.py)
uses de Bruijn terms and the original sort
table. At i=0,1,2 the two lengths were
(3,4), (4,5), (5,6). It checks the R
assignments and both decisions, using
weakening for repeated terms. The quantified
construction and finite-proof argument above
are informal. There is no claim that every
reduct has an R typing.

## 105. One substitution of a normal function defeats local normalization

**Result for the hidden product.** Already in the single
sort system e:e, (e,e,e) there are a closed normal type
L, a closed normal function F of a closed normal type T
and a normal B in K:L,x:T such that

    ⊢NF L:e                 ⊢NF T:e           ⊢NF F:T
    K:L,x:T ⊢NF B:e         K:L ⊢R B[F/x]:e
    K:L ⊬NF B[F/x]:e .                                   (111)

B[F/x] is itself normal. Closing with ΠK:L gives a
closed term of NF sort e with just one redex. Its only
one-step reduct has R sort e and **no NF typing**.
Moreover every assigned type in the indicated NF proof
of B still strongly normalizes after the substitution.
The obstruction is in sorting successive *new* assigned
types under introductions. Each of the types followed
along the infinite path is itself strongly normalizing.
The computation that produces the next one starts
again at an application. It does not continue a
reduction of its predecessor.

Here NF means the rules in [Erik Poll, Definition 7,
article p. 4](https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf#page=5)
read as **partial** rules in an arbitrary PTS. A
normal form mentioned in a rule must exist. Lookup
returns the normal form of the declaration. Application
requires an exact match and normalizes the substituted
return. Abstraction at A requires b:B and a sorting
of Πx:A.B and returns Πx:nf(A).B. The other rules
are the common ones. All NF conclusions have normal
assignments. Every NF proof gives an R proof with
normal body assignments at introductions, by inserting
only assignment reductions.

Poll assumes a normal form for **every assigned type
of the system** before Definition 7, Lemma 10 and
Theorems 11–12. The system here fails that hypothesis.
For example use the type without a normal form in
[C018](../research/claims/C018.md) as a declaration
and look up its variable. Thus (111) concerns dropping
the global hypothesis even with strong local substitutes.
It neither refutes Poll's conditional assertion nor
fills the [gap in its proposed induction](../sources/README.md#a-product-premise-in-polls-proof).
The construction targets exactly the product premise
in that induction. I checked the author version again
on 16 December 2026.

### Hide the application from the syntax

Keep **all** definitions of §104 except for the
declaration L of K and the formula M used both
inside C and in Mᵢ. In the one-sort system put

    L = ΠX:e.Πv:X.Πj:(X→e).j v
    b = K A v f
    M(A,f,v) = Πk:(Πu:(A→e). (e→u v)→e).
                   k f (λt:e.b) .

All displayed binders are fresh. The assignment
of b is f v. The assignment of k f expects e→f v.
But f and v are **separate arguments** in the
subject. For A:e, f:A→e, v:A available in R,
M has R sort e by using exactly f v as the
body assignment at t. The same works with
convertible assignments for f and v, joining
domains and lowering the result at f v to e.
For NF inputs of these exact normal types with
f v normal, this proof is an NF proof. Thus
the generic construction of C still works
and the R typings of §104 hold.

Write hats for normal forms of the indicated
components, justified in §§106–107. For i ≥ 0 set

    Nᵢ = M(Âᵢ, f̂ᵢ, v̂ᵢ)        z*ᵢ = f̂ᵢ v̂ᵢ
    T = Âᵢ→e                  F = f̂ᵢ
    B = M(Âᵢ, x, v̂ᵢ) .

Here Nᵢ is literally normal. It is B[F/x] and
the normal form of Mᵢ. The free K occurs in
v̂ᵢ as well as at the outside call. The function
F and the type T are closed. The test in (111)
uses a variable x, so x v̂ᵢ is normal. The closed
redex example is

    ΠK:L. (λx:T.B) F .

By §106 one can use the indicated NF proofs
of the components. This proves the positive
judgments just claimed. The proof of B uses
only the following assigned types mentioning
the distinguished variable x, up to weakening.

    x v̂ᵢ         e→x v̂ᵢ         (e→x v̂ᵢ)→e

Indeed v̂ᵢ and Âᵢ are available by weakening
and the declaration of k uses u. Check lookup,
the three applications of K, the introduction
at t, and the two applications of k. The only
new reduction needed in these assignments
after substitution is in z*ᵢ.

### Why normalization cannot succeed

In any R proof of Nᵢ:e follow the introduction
at t in the last argument of k. Every assignment
of its body reduces from z*ᵢ by projection from
K. The product premise requires sorting this
assignment at e. By (110), which still holds
with the new M, and confluence,

    nf(z*ᵢ) = Nᵢ₊₁ .                                     (112)

A normal body assignment would therefore require
a **proper subproof** of Nᵢ₊₁:e under the new
binders. Apply the same argument at that index.
Allow every extra binder and weakening as in
§104. In particular K keeps its literal normal
declaration. There can be no finite proof in
which every introduction visited on this path
has a normal body assignment. This proves
(111) and excludes NF for the closed reduct
by product inversion. No search failure is
involved.

The same proof even excludes insisting just
on a **product head** whenever one exists at
the visited sites. Use arbitrary reducts of
Mᵢ in the induction. The variable heads k
and K persist with the same argument positions.
The assigned body type reduces from zᵢ by
compatibility with reductions of the arguments.
Any product reduct of zᵢ reduces from Mᵢ₊₁
by (110) and first-product factorization.
It has the next required sorting in a smaller
proof. Thus some site must stop early. Conversely
one can choose Nᵢ₊₁ at any finite number of
successive sites, by (112) and assignment
reduction also on the domain for k f̂ᵢ.
Then choose z* at the last site.

Consequently the true R result here needs
neither ordinary conversion nor a final
expansion. The requested type e cannot step,
so both historical endings require that very
R judgment. The literal display remains a
separate question.

## 106. Direct normal typings for the inputs

The following formulas detail the premise construction
in (111). They avoid using substitution or subject
reduction for NF. As in §82 use τ for the term t
there and write PP X = (X→e)→e. For variables
x:U, X:e, F:PP X→X put

    W₀(x;X,F)     = x X F
    Wᵢ₊₁(x;X,F)   = λp:P X. x U τ (λw:U.p (F (Wᵢ(w;X,F))))
    D₀(x)         = x
    Dᵢ₊₁(x)       = λX:e.λF:(PP X→X). Wᵢ₊₁(x;X,F)
    lᵢ(w)         = p (F (Wᵢ(w;X,F)))
    Oᵢ            = λX:e.λF:(PP X→X).λp:P X.
                      Πx:U. x U τ (λw:U.lᵢ(w)) → lᵢ(x) → e .

These are the normal forms, respectively, of
δⁱ x X F, δⁱ x and δⁱ Ω for Wᵢ, Dᵢ and Oᵢ.
Indeed in δ u the body after the three binders
is σ u (λw:U.l₀(w)). Moving i shifts from u to
the predicate by the first computation in §104
gives the formula for Wᵢ₊₁. When u starts at Ω
use also the second computation. At zero unfold
Ω directly. All three formulas are normal by the
variable heads. Also U:e, τ:PP U→U directly
in NF by the display of §82. The formula Wᵢ
has NF assignment PP X by induction, since
the predicate argument at x U τ has type P U.
Dᵢ and Oᵢ then have NF assignment U. No head
here is a function obtained by converting its
declared type.

For a variable a:P U write a[0]=a and
a[i]=λw:U.a Dᵢ(w) for i positive. Thus a[i]
is the normal form of its iterated plus. Use

    Jᵢ(a) = Πx:U. x U τ a[i] → a Dᵢ(x) → e
    Eᵢ(x) = Πa:P U. x U τ a[i] → a Dᵢ₊₁(x) → e
    Δᵢ    = λx:U.Eᵢ(x)
    Âᵢ    = Πa:P U. Jᵢ₊₁(a) → a Oᵢ₊₁ → e .

These are the normal forms of J(a⁽ⁱ⁾), E(δⁱ x),
pᵢ and Aᵢ. For the last formula use
Aᵢ ↠ E(Xᵢ), then σ Xᵢ a ↠ J(a⁽ⁱ⁺¹⁾).
All have immediate NF proofs at e, except
Δᵢ which has assignment P U.

The remaining three normal forms are

    ĥᵢ = λx:U.λy:x U τ Δᵢ.λc:Eᵢ(x).
            c Δ₀ y (λa:P U.c a[1])
    f̂ᵢ = λc:Âᵢ. c Δ₀ ĥᵢ₊₁ (λa:P U.c a[1])
    v̂ᵢ = λa:P U.λh:Jᵢ₊₁(a).λv:a Oᵢ₊₁.
            M(a Oᵢ₊₁, h O₀ (λw:U.h D₁(w)), v) .

Unroll hᵢ on a fresh x when i is positive.
Only the annotations retain the shifts on x.
At zero normalize H directly. At Ω the first
two binders of ĥᵢ consume O₀ and ĥᵢ₊₁.
For v̂ᵢ unroll i+1 applications of S on C at
a fresh predicate. In each formula the heads
that could otherwise compute are bound variables.
In particular the argument of M in the middle
position in v̂ᵢ is neutral.

Here are the NF application checks that use
normalization of a substituted result. The
identities for these normalizations follow
by replacing the formal in the displayed
formulas and moving the shifts as in §104.
Equivalently do that calculation on the raw
formulas and use confluence with the displayed
normalizations. No typing is transported by
that use of confluence.

* With c:Eᵢ(x), the abstraction λa:P U.c a[1]
  has NF assignment Eᵢ₊₁(x). With c:Âᵢ it
  has assignment Âᵢ₊₁. In both cases applying
  c at the shifted predicate increases the
  index by one in both arguments of the return.
* With c:Eᵢ(x), the application c Δ₀ has
  assignment x U τ Δᵢ → Eᵢ₊₁(x) → e.
  This checks the body of ĥᵢ. Its product type
  is Πx:U. x U τ Δᵢ → Eᵢ(x) → e. With c:Âᵢ,
  the application c Δ₀ expects that product
  at index i+1 and then Âᵢ₊₁, returning e.
  Thus f̂ᵢ has assignment Âᵢ→e.
* With h:Jᵢ₊₁(a), the term λw:U.h D₁(w)
  has NF assignment Jᵢ₊₂(a). The first
  argument expected after h O₀ is exactly
  Jᵢ₊₂(a). The remaining return is
  a Oᵢ₊₁ → e. The NF case of M from §105
  now gives the last body sort e and the
  whole v̂ᵢ assignment Âᵢ.

At every abstraction the required product uses
the **written** domain. Each such domain above
is normal and has the displayed sorting. The
return sorts by the same formations on those
normal fields. These checks give all premises
without assuming (111).

## 107. No divergent reduction hidden in the chosen assignments

In both §105 and the variant in §108 below, **each
raw zᵢ is strongly normalizing** (SN), with β allowed
everywhere. This includes z*ᵢ and every possible
body assignment followed in §105. In §108 there
is also the surrounding product and possibly its
one opening step. This statement uses no global
normalization property.

Use the elementary head expansion test. In

    (λx:A.b) u q₁ … qₙ

SN of A, u and the head contractum with the
same trailing arguments suffices. Indeed b
is then SN since each step lifts under
substitution. The q's are SN as subterms.
A reduction avoiding the head step must be
finite, and taking it after internal steps
gives a reduct of the original contractum.
Also a variable spine with SN arguments is SN,
as is a binder with both fields SN.

### The shifts

For x a fresh variable and i ≥ 0 prove

1. δⁱ x is SN, also when applied to fresh X,F.
2. σ (δⁱ x) r is SN whenever r is SN and
   r (δʲ w) is SN for fresh w and 0 ≤ j ≤ i.

At zero the heads are variables. For the step
from i to i+1 expand back from σ (δⁱ x) r⁺
for assertion 2. Here r⁺ passes the tests up
to i by expanding back from r (δʲ⁺¹ w).
SN of the arguments δʲ w is available at the
previous indices. The other arguments of the
head steps are U, τ and σ (δⁱ x), all SN by
normality or assertion 2 with a variable test.
The binder annotations in τ are normal, also
when X is replaced by U. For assertion 1 use
the body of δ (δⁱ x) under X,F,p. Apply
assertion 2 at i with r = λw:U.p (F (w X F)).
Its tests are assertion 1 up to i, by head
expansion. This proves the two statements by
simultaneous induction.

They also hold with Ω in place of the starting
x, **keeping w a variable in the tests**.
In assertion 2 of this version take tests
through **i+1**. At zero, σ Ω r contracts
by the displayed heads to J(r⁺). This is
SN because its first field uses a variable
head and r⁺ w reduces at the head to r (δ w).
This last step uses the test at 1. The extra
test transfers under plus by the previous
paragraph. The variable calculation already
supplies all tests for the predicate used in
assertion 1. The abstraction λa:P U.J(a) is
SN by inspection. This also proves the base
of assertion 1, by using σ Ω r with r fresh
for Ω itself and the body calculation with
X,F fresh for Ω X F.

Now E(δⁱ x) and E(δⁱ Ω) are SN using variable
predicate tests. Hence so are pᵢ, pᵢ (δʲ x)
and pᵢ (δʲ Ω) for every j. Expand back from
E at the sum of the indices. This gives all
the tests for Δ in assertion 2, and gives SN
of J(pᵢ), Aᵢ and the corresponding expressions
with a variable predicate in place of Δ.

### The calls

* The heads of hᵢ on a variable or on Ω
  pass the successive shifts to H. For H
  after receiving the argument the annotations
  just checked are SN. The body has head c
  and arguments Δ, y and S c, all SN for
  variables c,y. This proves SN of hᵢ by
  taking a fresh argument. Giving H additionally
  hᵢ₊₁, and optionally a fresh s for c, proves
  SN of fᵢ and fᵢ s by the same test.
* Apply cᵢ to a fresh predicate a. The shifts
  pass a⁽ⁱ⁾ to C. The two remaining annotations
  are SN by the preceding tests. In the body
  of C the middle input h Ω h⁺ has variable
  head h. The other inputs are a⁽ⁱ⁾ Ω and
  the variable v. Inspect M. The k and K
  applications have variable heads. Its
  declaration uses u v with u bound. In §108
  the extra occurrence of the middle input
  applied to s also has variable head. All
  fields are SN. Expanding back gives SN of
  cᵢ, hence of every vᵢ.
* Consequently all fields in the instantiated
  Mᵢ are SN. Here it matters that the actual
  fᵢ and vᵢ are **never applied to each other**
  in those fields. In §108 use SN of fᵢ s
  under its binder. Expand back in the second
  part of (110). The supplied predicates,
  J(pᵢ₊₁), pᵢ₊₁ Ω, hᵢ₊₁ and vᵢ₊₁ are SN.
  This proves SN of aᵢ₊₁. Expand back in the
  first part using the SN shifted Ω arguments,
  σ Xᵢ Δ, E(Xᵢ), hᵢ₊₁ and vᵢ. This proves
  SN of zᵢ.

In particular the infinite passage from one
**proof premise** to another cannot be justified
by an infinite β path in any of these types.
A strategy requiring normalization of strongly
normalizing assigned body types alone would
already fail on (111).

## 108. A normal subject with a compulsory first opening

Take the seven-sort table of §89 and K of §103.
Use §104 again with only M changed, this time
to

    j = λs:A.[f s]          b = K A v j
    M(A,f,v) = Πk:(Πu:(A→e). (Πt:d.[u v])→e).
                   k f (λt:d.b) .

As in §103, open j v to [f v] at the introduction
and use that very domain at k f. The R proof
and (110) hold for the new formula. The terms
in §106 through f̂ᵢ do not involve M. Their
one-sort proofs still give R proofs. For v̂ᵢ
the middle input is neutral. Use the R proof
of the new M and the same exact annotations
to obtain v̂ᵢ:Âᵢ. In particular the type
assigned to v̂ᵢ is normal.

This time take Nᵢ to be the normal form of
Mᵢ, including the normalization **inside**
the argument j. The rest is as in §105.
Write ĵᵢ for that normalized j. Then

    f̂ᵢ v̂ᵢ ⇀ Zᵢ = v̂ᵢ Δ₀ ĥᵢ₊₁ (λa:P U.v̂ᵢ a[1])
    ĵᵢ v̂ᵢ ⇀ [Zᵢ] .                                       (113)

Indeed with a bound argument s the application
f̂ᵢ s normalizes in one contraction. This proves
the second equality on substituting v̂ᵢ after
the contraction. In particular the first entry
need not be [Nᵢ₊₁]. In Zᵢ the variable argument
has been replaced by a lambda and its head
still has **three** arguments to consume.
[The notation](#103-a-fixed-term-where-one-must-open-a-product-and-eventually-stop)
uses [Z] = Πs:r.Z with s unused.

We have Zᵢ:e in R directly. Apply v̂ᵢ as in
the calculation for c:Âᵢ in §106. For the
last argument, the application v̂ᵢ a[1] has
an assignment reducing to the indicated
normalized result under a, which sorts by
§106. Use this result at the introduction.
The same calculation with variable s gives
the R proof of ĵᵢ using p inside its body.
Now (113) permits [Zᵢ]:q as the entry on the
body path in Nᵢ. The application k f̂ᵢ can
lower its domain to the matching product.
Thus Nᵢ:e in R also in this variant.

By (109) every entry on that path **must**
expose the product with domain r. More
precisely, projection on the normalized call
gives a reduct of ĵᵢ v̂ᵢ. The terminal sort q
forces a reduct of [Zᵢ] by §89. If the next
product is exposed too, we have a sorting
of a product reduct of zᵢ in a proper subproof.
Use (110) again and repeat on arbitrary
reducts of Mᵢ₊₁, exactly as in §104. At
every stage the forced entry is SN by §107.
Some stage must leave the second product
unexposed. One can again visit arbitrarily
many stages by choosing [Nᵢ₊₁] and eventually
using (113). This establishes both parts
for a **closed normal** input ΠK:L.N₀ with
L the declaration type of §103. No ordinary
inhabitant of L is assumed.

[Finite witnesses](../experiments/overnight-identity-r2/normal_repeat.py)
use the positive R checker from §104 and
a separate implementation of the one-sort
NF rules for the premises of (111). For
i=0,1 the Nᵢ have 10729 and 14889 nodes
in §105, 11461 and 16037 here, before
closing with K. The checks include the
literal substitution in (111), the exact
positive sortings, the opening in (113)
and the four or three head steps to the
next product. They compare its normal form
at index zero with the independent term at
index one. They do not attempt the infinite
NF derivation. The exclusions and SN argument
are ordinary proofs, pending review.

## 109. When can a mark disappear from a hidden product?

**An exact test on raw terms for §7.** Suppose a
calculation first fills an open slot z by a, then
produces a product with a last field independent
of a variable c. The following criterion tells when
this field can **always** be obtained already with
z left open. Terms, reductions and observations
include annotations. No typing is required.

For n ≥ 0, say that a keeps c to depth n if

    for every finite argument list u and every 0 ≤ j ≤ n,
    a u ↠ Πy₁:D₁ … Πyⱼ:Dⱼ.V    implies    c ∈ FV(V).         (114)

The arguments in u are arbitrary raw terms. The
case j=0 tests the entire result. The binders
are fresh for c. A variable c and any spine
headed by c pass at every depth. So do the
two terms δ x for x and S d for d from §104.
After taking enough arguments they have the
persistent heads x and d. With fewer arguments
the same heads remain below lambdas. Formally,
join any proposed result to these forms by
confluence. Reductions of the forms keep those
heads, and a product or a c-free result cannot
lose that property on joining.

**Projection.** Condition (114) is equivalent
to the following implication for every raw
term T, slot z fresh for a and c, and 0 ≤ j ≤ n.

    T[a/z] ↠ Πy₁:D₁ … Πyⱼ:Dⱼ.V     with c absent from V
       ⇒   T ↠ Πy₁:E₁ … Πyⱼ:Eⱼ.V .                        (115)

The answer V, with its possible dependence on
the y's, is **the same term**. The domains need
not agree. In particular it is not enough to
prove mere convertibility of the answers. At
j=0 the c-free reducts of T[a/z] are exactly
the reducts of T omitting both c and z. V
cannot contain z by freshness. In the reverse
direction simply substitute in the open reduction.

### Proof

Relate an actual term on the left to an open
term on the right. Take equality, structural
congruence, and the following extra case at
any position.

    Any reduct of a u on the left may stand
    for any term on the right.                              (116)

Lift a through intervening binders. The list
u can contain terms using those binders.
Initially relate T[a/z] to T by (116) at
the replaced slots. The relation is stable
under substitution of related arguments for
a fresh bound variable. In the extra case,
substitute in the reduction and in the argument
list. The lifted a becomes a again.

Every reduction on the left can be matched
by zero or more steps on the right to give
related terms. It suffices to check a root
contraction. Inside (116) take zero steps.
For corresponding lambdas use substitution.
If the **operator** is covered by (116), add
the operand at the end of its list. The
contractum is covered by (116) at the entire
application, so again take zero steps. These
cases, equality and compatibility give the
claim by induction, allowing copying and
discarding in bodies and in annotations.

At the stated result, (116) cannot cover
any point on the successive codomains down
to V. That would contradict (114) with
the remaining number of products. Nor can
(116) occur inside V, by (114) at zero.
Tests still apply under binders. One may
rename bound variables in u to fresh free
variables for this argument. Thus all the
product nodes on the path are matched and
V is identical. Conversely if (114) fails
on a u, take T = z u with z fresh also
for the list and the result. The variable
head persists, so T cannot give the displayed
answer, even at depth zero.

The projection direction, including depth
zero, checked in Lean 4.33.1 on stdin using
[Rules](../formal/FrontierResearch/Rules.lean#L12-L57),
[Beta](../formal/FrontierResearch/Beta.lean#L8-L87)
and [Spines.feed](../formal/FrontierResearch/Spines.lean#L14-L16)
as cached at
[d5ffc42](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/d5ffc42d26658f9278216e1efcda4b8c745dfef3).
The local theorems `Hidden109.forget` and
`Hidden109.expose` used `propext` and
`Quot.sound`. Instead of FV they used two
renamings agreeing at some index, with
equality on the last field and inequality
in (114). Take renamings differing only
at c. The substitution at each free index
either kept it or supplied a. Different
images can be handled successively.
No typing or converse was tested in Lean.

## 110. Pulling the exact return through the list of calls

An assignment calculation on U with inputs
a₁,…,aₖ means that for each argument we
reduce the current type to a product, then
substitute this argument in its codomain.
Allow any further reduction at the end.
This is the raw calculation behind the R
application rule. Product domains have to
be matched separately when using it in R.

Suppose such a calculation ends at a product
of length n with final field V, with n=0
allowed. For i=1,…,k assume

* cᵢ is absent from V, and
* aᵢ keeps cᵢ to depth **k−i+n** as in (114).

Then U reduces to **k+n open products** with
the same V at the end. In particular V is
independent of the first k formal arguments.
There is no distinctness condition on the
cᵢ. Only the last n product variables may
occur in V from the k+n binders.

Indeed, just before substituting aₖ, apply
(115) to the codomain, at depth n. Retain
the product used for this application and
reduce its codomain as given by (115). This
is now an answer with n+1 products for the
shorter calculation. Work backwards. Conversely
an open tower with the given independence
provides the very same last field on *every*
list of k inputs. If the final target is
literal e and the observation gives only
conversion to e, reduce to e by confluence
before applying the test. For a nonnormal
target this last shortcut need not work.

### The open comparison in §82

Keep E, Δ and the variable c of **§82**.
Allow K an arbitrary declaration U, which
may itself hide the products. Suppose the
ordinary application

    c Δ y (K (δ x) (S c))

is possible under x:U₀, y:σ x Δ, c:E x,
where U₀ denotes §82's universe U and
K is declared earlier. This paragraph
uses δ for the shift called d in §82.
No choice of a fixed nondependent return
is assumed for K. The result is

    U ↠ ΠX:A.Πd:B.Πf:C.e                                  (117)

for some domains. The same conclusion
holds if the comparison is made on any
variable spine expecting a product with
last field e in that position, as long
as the two arguments of K pass the tests.

To prove it, the variable declaration of c
makes the next required domain after Δ,y
convertible to P(Δ (δ x)), hence to a
product with last field e. Ordinary generation
on K followed by the two applications gives
a raw calculation from U with result convertible
to that domain. To see this even with intervening
conversions, join the current result with the
ordinary product. Both product fields reduce,
so after the argument the result still has
the required conversion. At the end join with
the displayed product and keep the literal e.
Now apply the list result with k=2,n=1.
The open probes δ x and S c pass at all
depths. This proves (117) in the **actual**
sort alphabet. Functionality is unnecessary.

More generally, replace the receiving
argument type by any product ending in W,
where W omits c but may use f and x.
The same reasoning finds some W′ below W
and pulls the product back through S c,
before the second input was supplied.
It need not pull it back through δ x if x
is retained. Thus making a return depend
on f in this comparison still cannot
make the second slot essential in every
reduct. This is stronger than observing
that one actual call can eventually drop c.

### Returning to R

If U is an available R assignment of a
head h and reduces to k products ending
in V, consider an R derivation of h b₁ … bₖ
**starting with an assignment convertible
to U**. It can be retargeted to the exact
V[b₁,…,bₖ]. Indeed by induction the domains
of the given applications and the exposed
ones are convertible, by product injectivity
and substitution. Use the supplied argument
typing, join the domains by assignment
reduction, and keep the entire remaining
codomain. Repeat for every input, handling
any final weakenings by bringing the proofs
to the current scope. No formation proof of
an arbitrary reduct of U is needed. For a
variable h every R proof meets the initial
compatibility condition by lookup. For
other heads the condition matters.

Consequently **any** actual R-typable full
three-argument K call in this example has
R assignment e. If one starts with any R
assignment of that call, it too reduces to
e by conversion and confluence. At (104)
this eliminates the bᵢ edge uniformly,
even after changing K's last return while
keeping the open comparison. It does not
eliminate a different obstruction in an
argument or imply success at a different
required sort. In §108 the probe j v can
itself produce a product, and the required
new sorting tests the field reached after
it opens. There is no such literal terminal
comparison for that field.

## 111. Replay under a change of declaration after enough arguments

Here is a sufficient test for the actual
introduction in §7. It handles arbitrary
tables and permits a nonnormal final field.
It uses only **one** observation of the
new assignment for each changed variable.

Start with the R proof and compatible
substitution σ of §8. Mark a variable
h:T whose image has R assignment U ≡ Tσ
in the target context. The case of §7
uses the identity on variables and U the
changed declaration. Do the following for
each mark.

1. Starting at T take the first weak-head
   product, then the first weak-head product
   in its open codomain and so on for k
   products. Require these to exist. Call
   the last **unreduced** field B, in k
   fresh formals. At k=0 take B=T.
2. Require U to reduce to k products with
   final field Bσ in those formals, leaving
   them as variables. Only the last field
   has to match. For example if B omits
   the k formals, the observation of §110
   with n=0 and V=Bσ suffices. A different
   sufficient test is that Bσ be normal,
   by confluence on the open products.
3. In the original proof, including the
   product premises, whenever the **immediate**
   body of a lambda is h a₁ … aⱼ, require
   j ≥ k. Unsupplied occurrences elsewhere
   and occurrences in argument position
   are unrestricted by this test.

Then the proof of m:L replays at mσ with
an assignment below Lσ. It replays exactly
unless m itself is a marked variable with
fewer than its k arguments, including zero.
In particular the original sort in a sorting
judgment is preserved. If k=0 the image can
already take Tσ by assignment reduction.

### Proof

Every R assignment of the original prefix
h a₁ … aₖ reduces **from** B[a₁,…,aₖ].
Indeed at each stage the first weak-head
computation in step 1 still works after
substitution of the earlier arguments.
By [first-product factorization](../formal/FrontierResearch/TwinStream.lean#L41-L49)
the product used at that stage is below
the indicated one. Substitute the unchanged
argument into its second field. This induction
also permits all assignment reductions and
weakenings. It explains why using a merely
convertible open field at step 1 would
not suffice.

Induct on the original proof. Before k
arguments use the weak conclusion of §8,
joining domains. At the kth application
this gives an R spine on the images starting
at U, using only assignment reductions at
its head and intermediate prefixes. One can
equivalently keep the original argument
subproofs after replay, lifted through any
final weakenings, and assemble this spine
afresh. Apply the last paragraph of §110
to step 2. The exact assignment obtained is

    (B[a₁,…,aₖ])σ .

It reduces to the original requested type
after σ, by the preceding paragraph. Any
further application preserves exactness by
joining only domains. At an abstraction,
first recover the product sorting by its
literal result, then use the exact assignment
for the body given by step 3. The remaining
rules are as in §8. In particular the argument
does not need a test just on the written
syntax to cover the product premises.

### Control with a real change of assignment

Use e:e, (e,e,e). Write I(X)=(λv:e.v) X.
The two declarations and the wanted open
return are

    D = Πw:e.I(w)
    T = ΠX:e.Πy:I(X). D
    U = ΠX:e. (λA:e.Πy:A.(λB:e.D) A) X .

Both types have R sort e. U is convertible
to T, but cannot reduce to it. Exposing
the second product in U leaves the domain
X, which cannot reduce to I(X). The two
open probes c:e,d:c on U can reach D.
The test pulls D back before both inputs.
Hence λt:e.h I(e) e can still take e→D
when changing h:T to h:U. At the second
argument e cannot be assigned I(e) by R.
Join by reducing the domain. This is a
literal nonnormal answer. Replacing U by
its normal form instead would not admit
the exact answer D for this body. Lookup
and two projections give only Πw:e.w.
This control still satisfies historical EP.

For C106's J′ to J, after three inputs
the old open return F ((λv:X.v) x) is
**not** reachable from F x. So the test
does not settle the fixed identity. It
identifies the direction of the missing
comparison. It allows earlier differences
in products to be completely arbitrary
when their open returns can be matched.

## 112. Which later arguments can be left unrestricted?

The exact boundary has a variant for an
**interior** rather than final slot. Allow
three operations on a current raw expression.

* Take a compatible reduction.
* Apply it as a function to an arbitrary term.
* When it is a product, substitute an arbitrary
  term in the codomain and continue with that
  result.

An observation records the external arguments
and which of the last two operations each uses.
It does not prescribe the internal reductions.

Suppose every result of these operations
from a still contains c, including the result
of zero operations. This suffices to replace
a by the free slot z in **any** observation
on T[a/z] with c-free final result, keeping
both the observation and the result exactly.
The external arguments are held fixed,
with z fresh for them. Hence one can then
substitute any other input for z.

Indeed enlarge (116) to include all results
from a by these operations. The relation
still lifts through fresh binders and is
stable under instantiating them. For the
latter, substitute in every intermediate
term and in each arbitrary operand. For a
reduction, project as in §109. For a new
application use the same argument on the
right. For a product projection, either
the products correspond, in which case
substitute in their related codomains, or
the entire left product is in the enlarged
(116). In that last case the remaining
operations can only give a result still
containing c, which is impossible. At
the end no occurrence of (116) can remain.

The condition is also necessary for this
universal observation test. If it fails
start at T=z. A variable cannot undergo
any product projection after applications,
and always keeps z if there are no such
projections. Choose z fresh for the finite
countertest. A useful special case of the
condition is a term that keeps c at depth
zero and cannot expose any product on any
list. Every attempted observation from that
term is then just applications and reductions.
This covers δ x and S c with their own marks.

### Three failure tests

All examples have positive ordinary and R
typings over e. The variable marks are fresh.

1. For c:e the normal a=λf:(e→e).f c
   retains c when considered alone. But it
   drops c on the constant λx:e.e. A variable
   on the same argument cannot yield e.
   The universal list in (114) matters.
2. The type a=Πv:c.e retains c after every
   list of applications, yet its last field
   at depth one is e. A free slot cannot
   expose this product. Testing only depth
   zero would miss this.
3. The type a=Πf:(e→e).f c even keeps c
   to every depth in (114). Its only
   nonempty product path ends in the neutral
   f c. Let h:ΠX:e.X and b=λx:e.e.
   The application h a b can return e in R.
   But h z with z:e cannot even expose the
   product needed for b. In this example
   the first input passes (114) and the
   **later** input has no mark at all.
   The product operation on a with b gives
   b c and then e. The stronger condition
   above fails exactly there.

[Finite checks](../experiments/overnight-identity-r2/tails.py)
compare both sets of last fields after
deleting the mark or the slot in 63 small
tests, with 36 surviving answers counted
across tests. They enumerate the eight
reducts of U from §111 and four possible
last fields after two products, check the
positive R proofs, and exercise all three
boundaries. Exhausting the implemented
limit would be inconclusive. Only (115)
has the targeted Lean checks here. The
replay proof, the observation test and
the applications are ordinary arguments.

## Evidence and limits

Run from the repository root with Python 3.12.5, one process, no external
packages, random inputs or proof search.

```sh
python3.12 -B experiments/overnight-identity-r2/check.py
python3.12 -B experiments/overnight-identity-r2/arguments.py
python3.12 -B experiments/overnight-identity-r2/returns.py
python3.12 -B experiments/overnight-identity-r2/fixed.py
python3.12 -B experiments/overnight-identity-r2/boundary.py
python3.12 -B experiments/overnight-identity-r2/anchors.py
python3.12 -B experiments/overnight-identity-r2/erase.py
python3.12 -B experiments/overnight-identity-r2/lower.py
python3.12 -B experiments/overnight-identity-r2/receiver.py
python3.12 -B experiments/overnight-identity-r2/send.py
python3.12 -B experiments/overnight-identity-r2/dummy.py
python3.12 -B experiments/overnight-identity-r2/bracket.py
python3.12 -B experiments/overnight-identity-r2/shared.py
python3.12 -B experiments/overnight-identity-r2/marked.py
python3.12 -B experiments/overnight-identity-r2/one.py
python3.12 -B experiments/overnight-identity-r2/late.py
python3.12 -B experiments/overnight-identity-r2/literal.py
python3.12 -B experiments/overnight-identity-r2/expose.py
python3.12 -B experiments/overnight-identity-r2/fork.py
python3.12 -B experiments/overnight-identity-r2/nested.py
python3.12 -B experiments/overnight-identity-r2/concealed.py
python3.12 -B experiments/overnight-identity-r2/signed.py
python3.12 -B experiments/overnight-identity-r2/views.py
python3.12 -B experiments/overnight-identity-r2/selector.py
python3.12 -B experiments/overnight-identity-r2/openinput.py
python3.12 -B experiments/overnight-identity-r2/protected.py
python3.12 -B experiments/overnight-identity-r2/projection.py
python3.12 -B experiments/overnight-identity-r2/observe.py
python3.12 -B experiments/overnight-identity-r2/predicate.py
python3.12 -B experiments/overnight-identity-r2/lamstore.py
python3.12 -B experiments/overnight-identity-r2/discard.py
python3.12 -B experiments/overnight-identity-r2/tags.py
python3.12 -B experiments/overnight-identity-r2/closedhead.py
python3.12 -B experiments/overnight-identity-r2/nestedjoint.py
python3.12 -B experiments/overnight-identity-r2/closecontext.py
python3.12 -B experiments/overnight-identity-r2/closedtests.py
python3.12 -B experiments/overnight-identity-r2/scope.py
python3.12 -B experiments/overnight-identity-r2/localpair.py
python3.12 -B experiments/overnight-identity-r2/hiddenpair.py
python3.12 -B experiments/overnight-identity-r2/onehidden.py
python3.12 -B experiments/overnight-identity-r2/crossing.py
python3.12 -B experiments/overnight-identity-r2/continuation.py
python3.12 -B experiments/overnight-identity-r2/sortcuts.py
python3.12 -B experiments/overnight-identity-r2/forced.py
python3.12 -B experiments/overnight-identity-r2/flow.py
python3.12 -B experiments/overnight-identity-r2/probes.py
python3.12 -B experiments/overnight-identity-r2/repeated.py
python3.12 -B experiments/overnight-identity-r2/normal_repeat.py
python3.12 -B experiments/overnight-identity-r2/tails.py
python3.12 -B scripts/check.py
git diff --check
```

These are scoped controls and infrastructure checks. They do not run
the repository reproduction suite or formal build. No registration,
shared ledger or main update is included in this draft. The self-loop
and delay notes linked above are other workers' branch evidence.
The underlying loop construction is credited in
[C018](../research/claims/C018.md). The [earlier family proof](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/3b4c94e5e1af2a0fe902f4e08a1de3230091144b/notes/2026-12-14-product-depth.md#the-same-seed-really-does-pass-h)
already gives handling for that seed. Here the rank test proves
the chosen sort on each reduct, and separately gives the finite
representation used for the closed identity. Historical EP stays open.
