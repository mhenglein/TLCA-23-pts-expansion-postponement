# A closed lambda whose type forces infinite descent

16 December 2026 · [#141](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/141) · Ordinary proof for the [traditional rules](../research/problem.md)

**Theorem.** In the one-sort system e:e with product rule (e,e,e), there
are closed terms Z and M with

    ⊢D Z : M         ⊢D M : e
    for X = Z or M,    X ↠ x   implies   ∀ T, ¬ (⊢R x : T).

M is the [checked product](2026-12-16-independent-test-of-the-paired-return.md).
Z makes the obstruction visible. For two declarations and six arguments
defined below, the judgments take the form

    Z = λd:Cᵀ.λl:Hᵀ. d α        M = Πd:Cᵀ.Πl:Hᵀ. Y.

Even R can type the open call d α (see the control below). Abstracting
over l forces a proof that its assigned type is well formed. Each such
proof would contain a smaller proof of the same kind.

## Rules in use

Use variables, sorts, application, annotated λ and Π up to bound names.
Write ↠ for zero or more β-contractions anywhere, including in
annotations, with capture-free substitution. Use e:e in the empty
context. Given Γ ⊢ A:e, extend by fresh x:A, type x at A and retain
earlier judgments by weakening. Form Πx:A.B at e from A:e and B:e
under x:A. Apply f:Πx:A.B to a:A to get f a:B[a/x]. Write → for a
nondependent product. The rule

    Γ,x:A ⊢ b:W       Γ ⊢ Πx:A.W : e
    ─────────────────────────────────
         Γ ⊢ λx:A.b : Πx:A.W

uses the **same judgment** in both premises. D permits changing a
type to any β-convertible type of sort e. R permits changing A to B
only if A ↠ B, with no sorting condition on B.

## The finite terms

The following shorthand checks two columns at once. It adds no pair
types to the calculus. A family A consists of A₀:e and a type A₁[u]:e
depending on u:A₀. Write x:A for two declarations x₀:A₀, x₁:A₁[x₀].
Define two families of particular interest by

    Fam₀ = e      Fam₁[T] = T → e       (types with a family)
    El₀  = e      El₁[T]  = T           (types with an element).

A point of Fam therefore names a family, with A₁[u] read as application
of its second component to u. Conversely reify a family as the two
terms A₀ and λu:A₀.A₁[u].

For a list Γ of paired declarations write z for its expanded list of
variables. Define the paired product, with ⇒ for its constant case, by

    (Π̂ Γ.B)₀    = Π Γ.B₀
    (Π̂ Γ.B)₁[h] = Π Γ.B₁[h z].

Paired abstraction λ̂ binds the whole list in **each** component,
and application feeds both components of each argument to each
function. For example (h x)ᵢ = hᵢ x₀ x₁. These conventions respect
typing by the ordinary rules, since (λ Γ.b₀) z ↠ b₀. A single term
applied to a pair just receives both arguments.

One kind of map below has a different first component. Write f:A ⇝ B for

    f₀:A₀ → B₀,    f₁:Πu:A₀.A₁[u] → B₁[f₀ u],
    f·x = (f₀ x₀, f₁ x₀ x₁).

Use the following finite definitions. The equations defining τ, j and
Δ denote abstractions on the displayed inputs. Other operations such
as σ and + insert syntax. Take fresh binders throughout.

    P X = X ⇒ Fam                 D₂ X = P X ⇒ Fam
    U   = Π̂ X:Fam. Π̂ f:(D₂ X ⇝ X). D₂ X
    move(p) = λ̂w:U. p (f·(w X f))             (given X,f and p:P X)
    τ₀ a₀ X f p = a₀ move(p)
    τ₁ a₀ a₁ X f p = a₁ move(p)                (a:D₂ U)
    σx = x U τ                δx = τ·(σx)
    m⁺ = λ̂x:U. m (δx)         S m = λ̂p:P U. m (p⁺)

    J(p) = Π̂ x:U. σx p ⇒ p x ⇒ El
    E(x) = Π̂ p:P U. σx p ⇒ p (δx) ⇒ El
    j p = J(p)                Δ x = E(x)        (reified families)
    Ω = τ·j

For example, p:P X expands to p₀:Πx:X.e and p₁:Πx:X.p₀ x → e,
where x expands to two variables. U as an argument is reified. In x:U
use (λu:U₀.U₁[u]) x₀. In j₁ bind h at J(p)₀, and
in Δ₁ bind b at the written application Δ₀ x. Keep other displayed
product templates inline. In particular J(p) and the application j p are
convertible, even where their syntax differs.

**Typing check in D.** With X,f in scope, w X f:D₂ X, so move(p):P U.
The first equation for τ omits a₁. The second returns a function of
type (a₀ move(p)) → e, precisely the required predicate after unfolding
τ₀. Thus τ:D₂ U ⇝ U. Consequently σx:D₂ U, δx:U, and p⁺:P U for
p:P U. This forms J and E and gives j:D₂ U, Δ:P U and Ω:U.
Substituting U,τ for X,f turns move(p) into p⁺, so

    σ(δx) p ↠ σx (p⁺)          σΩ p ≡ J(p⁺).

The first holds componentwise. The second follows by unfolding j,
comparing the types and then the predicates at a fresh argument.
Here ≡ denotes β-convertibility. For pairs of type El put

    F(T,b) = Πk:((e → T) → e). k (λt:e.b).

This has type e. Define two telescopes and ordinary bodies

    L = (p:P U, h:J(p), v:p Ω)       B = F(h Ω h⁺ v)
    R₀ = (x:U, y:σx Δ, c:Δ x)        N = F(c Δ y (S c)).

Indeed h⁺:J(p⁺) since its last two input types at x are
σ(δx) p and p (δx). These match σx (p⁺) and p⁺ x. Likewise
c:E(x) gives S c:E(δx) since the last two input types at p
are σx (p⁺) and p⁺ (δx), with p⁺ (δx) ↠ p (δ(δx)). Thus h Ω
accepts h⁺ and c Δ y accepts S c at Δ (δx) ≡ E(δx). Both calls
return points of El.

    C = λ L.B        Cᵀ = Π L.B          H = λ R₀.N       Hᵀ = Π R₀.N
    Γ = d:Cᵀ, l:Hᵀ
    a = (C,d)        b = (H,l)           α = (Δ, b, S a)
    α expanded = (Δ₀, Δ₁, H, l, (S a)₀, (S a)₁).

Here C and H return types. The declarations assign those types to the
results of d and l. Indeed a:Π̂ L.El and b:J(Δ) by contracting C and H
on the formal variables. Also S a:E(Ω), since the remaining inputs
to a (p⁺) have types J(p⁺) and p⁺ Ω, convertible to σΩ p and p (δΩ).
So α fills L. Let Y be B with α substituted. We have d α:Y by
application and Y:e by substitution into B:e (induct on the rules,
lifting the substitution under binders). Product formation and two
abstractions give the asserted D typings of M and Z. Also C α
contracts to Y in six head steps. No later call needs a typing.

## Why every reduct fails

Keep the original declarations of d,l as bounds even when their actual
declarations reduce. Allow any fresh suffix.
Use this partial calculation on raw terms, with literal products only
and all new binders distinct from d,l.

    ∂d = Cᵀ       ∂l = Hᵀ        ∂(λx:A.m) = Πx:A.∂m
    ∂(m u) = W[u/x]              if ∂m = Πx:A.W.

**Bound.** Whenever ∂m is defined, m ↠ m′ and m′ has R type W,
then ∂m ↠ W.

* One β-step of m leaves ∂ defined and reduces its value in zero
  or more steps. At the root, substitution for the fresh bound
  variable commutes with ∂ by structural induction, so the value
  is unchanged. Inside an operand, reduce all substituted copies.
  Inside an operator use induction and the fact that a reduct of
  a product is a product with reduced fields. Inside a lambda use
  compatibility, including for its annotation. Iterate.
* On the resulting term, invert the R proof. Lookup gives a reduct
  of the original declaration. By induction, abstraction builds a
  product over a reduct of the calculated body type. At application
  the actual operator type reduces **from** its calculated product, so
  substituting the very same operand in the codomains gives the
  required reduction. Trailing type reductions compose.

For inversion and proof size one can erase explicit weakenings, allowing
direct lookup and e:e in any context. Indeed a proof in these relaxed
rules lifts to any extension preserving lookup, by induction extending
the inclusion under binders. Thus every R proof gives a finite relaxed
proof. The bound works there too.

Let c range over a, S a, S(S a), … and h over b, b⁺, (b⁺)⁺, …
independently. We need just two equations on the second components.

    ∂((h Ω h⁺ c)₁)     = F(c Δ h⁺ (S c))
    ∂((c Δ h (S c))₁)  = F(h Ω h⁺ (S c)).

To see this, ∂ of each head's second component starts with six products
ending in N for l or B for d. Each shift wraps two lambdas around
the previous head applied to two inputs. Thus ∂ removes two products
and restores two. Neither terminal body mentions its first two
variables, so its dependence on the last four stays literally unchanged.
Induction on the shifts and substitution of the six arguments give the
equations, before any reductions.

Suppose there is a relaxed proof assigning **any** type to **any reduct**
of either F(h Ω h⁺ c) or F(c Δ h (S c)). Minimize its size over
all choices of c, h, context, reduct and type. Each equation sends
one form to the other. In any reduct the outer product survives and
the codomain still has variable head k applied to a lambda.
Invert product, application and abstraction, stripping trailing type
reductions each time.
If the lambda body received W, its introduction required a proof sorting
Πt:e.W. Inverting that product gives a **strictly smaller proof sorting
W** under k,t. By the bound and the equations, W is a reduct of the
other form. This contradicts minimality. The descent is in finite
proofs, with no bound on β-reduction and no R subject reduction.

Y is the first form with h=b and c=S a. Inverting both closing
products excludes every assignment of every reduct of M. For Z,
a reduct still starts with two lambdas. Since ∂(d α)=Y, the inner
abstraction can receive only a reduct of Πl:Hᵀ.Y. Thus the **outer**
abstraction's product premise would sort a reduct of M, impossible.

Historical postponement for a target A requires either R at A or
R at some B with A ↠ B and an R sorting of A. Both need an R
assignment to the same subject. Neither exists, even allowing any
reduct as subject and any target. For M the original target e cannot
reduce further. For Z even the sorting premise for a last expansion fails.
The proof also excludes the weaker request for a typing of Z at
any reduct of M without that premise.

## What gets shorter

The [identity draft, §§113–115](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/717cdc8f4ff8589a53d4cc5409518cf55ddc77f5/notes/overnight-identity-r2.md#L29-L451)
supplies the paired construction. The [independent proof](2026-12-16-independent-test-of-the-paired-return.md)
follows a sequence of alternating rows with four term parameters.
Here the two equations close directly on two independently shifted
pairs. The same six binders per telescope remain. The shorter subject
uses a single variable call in place of the instantiated frame.

[§123](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/717cdc8f4ff8589a53d4cc5409518cf55ddc77f5/notes/overnight-identity-r2.md#L1323-L1410)
adds a fresh v with the same final declaration as d and uses the six
arguments twice, in k α (λt:e.v α). This gives a normal product Q(C)
and the draft proposes a predecessor differing in v's declaration
by one β-step. For EP we can use d itself and let the abstraction
over l force the sorting. We give up that one-step comparison and
the sort target for Z.

[§§125–127](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/717cdc8f4ff8589a53d4cc5409518cf55ddc77f5/notes/overnight-identity-r2.md#L1544-L1898)
ask more of the input. The three contractions apply a function to the
polymorphic identity and then apply that identity to a type and a
variable. The draft puts the failure at the normal endpoint and gives
the starting call an R typing. All-reduct exclusion cannot start at
such a call. Neither the identity argument nor the archived typing
certificates are used here.

| Subject | Tree nodes | β-redexes | Distinct subterms |
| --- | ---: | ---: | ---: |
| Checked M | 4,382,253 | 10,545 | 341 |
| Z | 2,377,821 | 5,717 | 322 |
| Normalized Z | 1,664,959 | 0 | 828 |
| §123 Q(C), syntax only | 3,079,445 | 0 | 867 |

Count one node per variable, sort, application, λ or Π, including
annotations. Share identical de Bruijn subtrees only in the last
column. Z saves 45.7% of M's tree nodes **as a subject**. The full
judgment Z:M still contains M. Normalization increases the number
of distinct subterms of Z from 322 to 828.

**Finite check and corollary.** Reducing children before a root redex
took 720 and 2,031 contractions for the two declarations and
109, 220, 2,031, 0, 1,762, 90 for the six arguments. Since d is
a variable, these 6,963 contractions give a closed normal reduct of
Z. It still has D type M by [ordinary subject reduction](../formal/FrontierResearch/Subject.lean#L127-L129)
and lacks every R type by the theorem. This calculation concerns the
subject alone. It uses no normalization assumption on M.

## Crosswalk and controls

| Ordinary argument | Checked counterpart |
| --- | --- |
| U, τ, Ω, Δ and α | [Syntax](../experiments/paired-return-independent/syntax.py) uses highU/highV, pairedTau/pairedUpsilon, bigO/bigO1 and bigD/bigD1. The six arguments follow progC in seedT. |
| Y and M | [reaches](../experiments/paired-return-independent/negative.md#exclusion-of-both-endings) takes seedClosed to counter. Y is frames 0. The baseline obtains D by subject reduction from the [R seed](../experiments/paired-return-independent/positive.py). |
| ∂ and the two equations | [Track.step and assignment](../experiments/paired-return-independent/negative.md#a-bound-stable-under-reducing-the-subject), [Six.wrap and Six.run](../experiments/paired-return-independent/negative.md#two-shifts-on-six-arguments), then State.gives. |
| Minimality and endings | [loss](../experiments/paired-return-independent/negative.md#strict-descent) descends in the relaxed tree. `negative` and `noEnding` quantify over all reducts and assignments of M. |
| Z | [Additional stdin test](../experiments/paired-return-short/probe.py) checks `bareR`, `shortNegative` and `shortResult`. |

Run from the repository root with Python 3.12.4 and the pinned Lean
4.33.1 on PATH. The original run used the generators and imports at
[ae84370](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/ae84370e6325ee8a3839ac13d66cf969cb822cd1).

```sh
python3.12 -B experiments/paired-return-short/measure.py
LEAN_NUM_THREADS=1 python3.12 -B experiments/paired-return-short/probe.py
```

[measure.py](../experiments/paired-return-short/measure.py) compares the
six contractions with projections from Cᵀ and checks the normal form
against separate normalization of all eight pieces. These counts and
normality checks are computations outside Lean.

The stdin test asks the positive generator to type a use of d α
without the lambda. Lean checks the resulting R subproof under just
d,l. Direct comparison with Y exceeded the heartbeat limit in an
initial test. The successful proof uses ∂ to show that the obtained
assignment reduces **from** Y, converts back in D and abstracts.
It checks Z:M and rules out any R type and either historical ending
for every reduct of Z using the original exclusion for M. All three
reports list only `propext` and `Quot.sound`.

* With the [shortened generator](../reviews/paired-return-simplification.md), Lean stdin is 1,424,032 bytes, SHA-256 `6b3176887933de219fe8144e097154f17df4779594e6ce74d61aa588c3543095`.
* Original Lean stdin, 1,600,010 bytes, SHA-256 `605f218a96f4a0b116f2a35993eae7d684f52ecdb95873a77909ec6ca6548c11`.
* Ten fresh imports, concatenated source SHA-256 `74f5f241bef4e33fee03d70d137c607ca7a3495c9f708b6f5d85ae2fbbdf1a7f`.

The product premise of abstraction is essential to this argument.
No claim is made about classification-based abstraction, priority or
minimality of the terms.
