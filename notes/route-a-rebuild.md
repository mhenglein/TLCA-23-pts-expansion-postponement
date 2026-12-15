# Testing a loop even when the caller rebuilds it

15 December 2026 · [Route A](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/136) · [Experiment](../experiments/route-a-closure/rebuild.py) · Informal argument for review. [Historical EP](../research/problem.md) remains open.

**Result.** Given an ordinary typing of the original input, search for an R sorting on finite unfoldings without testing conversion at applications. The caller can assemble the very same loop from parts, even inside a declaration. The [private marker](route-a-sealed.md) is unnecessary for this test. We lose the guarantee that the open terms themselves have ordinary typings.

## First try to break the test

Use e:e and eee. Take the [machine](route-a-active.md#programs-and-finite-tests) with α replaced by e throughout. Take L = e and G(g) = e→g. Then Wᵢ ⇝ e→Wᵢ₊₁. Write W₀ = f b at the final application, let A be the counter type of b, and put

    t = (λz:A.f z) b                Q(s,t) = Πh:(ΠX:e.X). Πk:(t→e). k (h s).

Then t → W₀. The counter typing and a join at the input of f give t:e in R, so Q(W₀,t):e in R. Inversion at h,k requires s ≡ t even in D. Cut just the first W₀ as below. At every depth n it now reduces to n arrows ending in the variable g. The second still produces arbitrarily many arrows. Confluence and product injectivity rule out an ordinary typing of the cut. Checking conversion here would give a false alarm at **every depth**.

## Statement and search rule

Fix P with e:e and (e,s,e) for every sort s. Let F have the same sorts with all axioms and product rules. Use an R-valid prefix Γ, arbitrary L over Γ and G over Γ,g. Select one or more disjoint whole Wᵢ for this program in further declarations Ψ and subject M. They use only Γ, but all other syntax is unrestricted. In particular unselected copies stay intact. Require **some ordinary sorting of M in Γ,Ψ in F**. A real D seed in P suffices. At n above all selected indices replace just the indicated occurrences by

    Xₙ = g        Xᵢ = B(G[Xᵢ₊₁/g])        B(t) = (λp:(e→L).p e) (λd:e.t)

with d fresh. Use Γ,g:L,Ψₙ. Write R′ for the R rules, including context validity and reduction of assignments, with only this change. Given f:Πx:E.C and a:A, assign f a the type C[a/x] using the following test.

* Follow lambda bodies and function children in the **written** a. At a variable accept.
* At a sort or product require d ≥ 0, where d counts lambdas minus applications along this path. Require A and E each to reduce to d products down the codomains ending at the same literal. Ignore the domains.

For any literal s the proposed equivalence is

> Γ,Ψ ⊢R M:s iff Γ,g:L,Ψₙ ⊢R′ Mₙ:s at some allowed n iff the latter holds for every sufficiently large n.

To refute EP this still needs D in **P** and loss at arbitrarily large depths. The [literal test for nonliteral failures](route-a-sealed.md#claim-and-consequence-for-both-endings) still applies. R′ alone accepts Q(e,t) above. In the full two-sort table it also accepts Πk:((1→0)→0). k (λd:0.0). Equal endpoints do not align the unequal domains. Both lack even the F promise.

## Recovering the missing comparisons

Use the [chain calculation](route-a-demand.md#why-no-comparison-is-needed). In D in F, all assignments of a variable-ended chain agree up to conversion. In the other case the chain determines all product domains up to conversion. Only the final literal can vary. At a lambda prepend its written domain. At an application pop a product and substitute the written argument into the tail. An empty stack there is impossible. In particular any two product assignments of the function have convertible first domains. In R′ itself a nonvariable-ended chain **has** a literal after exactly d products in each assignment, by these same pushes and pops and persistence under assignment reduction.

Consider either no filling or filling g by Wₙ:L. Assume the latter has this D typing in F. If a filled subject has any D typing in F in its filled context, then **each R′ derivation on the open subject has all application comparisons valid after filling**. It also yields that exact filled assignment in D in F.

Induct on the derivation with lookup in assumed valid contexts. At g use the given typing. Other lookup and axiom cases are direct. Generation supplies the promises for product components and lambda bodies. At introduction the recovered body assignment has a sort by ordinary correctness and the full axioms, so apply induction also to its formation proof. At an application take D premises for the filled application by generation. Induction types both filled children at the filled assignments. The function domains agree by the chain calculation. Thus the filled argument has a D typing at the required domain up to conversion. Compare it with the recovered one. A variable endpoint remains a variable endpoint, even at g since the chain of Wₙ ends in a bound variable. Otherwise the terminal check survives filling and fixes the only possible difference. Convert to the sorted input domain in F. Assignment reduction uses ordinary subject reduction and conversion. Context extensions are handled oldest first.

With no filling, replay that same derivation in R in P. At every application join the two assignments at the domain, reducing only that input in the function product. This preserves the exact codomain instance. This argument uses no R subject reduction.

## From a successful cut back to R

By [open program extraction](route-a-sealed.md#what-a-typing-forces-on-the-open-program) in D in F at one selected call, L is sorted and G:L under g:L. The dummy in U uses e:e. Extraction uses the written handler and the constant handler substitution, independently of any recognition of other copies. Thus B(G):L and all Wᵢ:L in F.

Take an R′ proof on a cut. Its context includes a sorting of L. Invert into an innermost written B(G), which exists also for constant G. Remove unused declarations after Γ,g:L in this subproof. R′ admits thinning just as R does. In lookup form every assignment uses only the subject variables and those of their declarations transitively. Substitution and reduction preserve that support, including in the terminal test. Thus induction removes the unused entries from the premises, restoring validity from the retained prefix. Apply the **no filling** case above to L and B(G) with their F typings. This gives ordinary R proofs in P. Inverting B(G) at its lambda argument yields G:V and V:q with V ≡ L. The [counter construction](route-a-sealed.md#what-a-typing-forces-on-the-open-program) therefore gives Wᵢ:L exactly in R.

Now fill g by Wₙ. Every filled Xᵢ has D type L in F and converts to Wᵢ. Replacing the selected Wᵢ by these filled terms preserves the F promise, by generation and context conversion. At an intact call its old assignment converts to L by the variable endpoint. At applications the new argument gives a convertible instance. At binders move the old body typing to the new declaration before replacing in the body. Any required old type has a sort in F by correctness. This applies also to the declarations in order.

Use the filled conclusion above **only to certify the comparisons**. Then apply the [directed pairing](route-a-sealed.md#from-the-cut-back-to-the-call) to the original R′ proof on open syntax. The sole changed induction case is application. Its right product domain and right argument assignment each convert to their own filled left term. Those filled terms convert by the certified comparison. Join on the right, keeping the codomain unchanged. All other cases use the original proof. In particular the intact box has only results below L by lookup of p, regardless of the relaxed test. At (λd:e.t) e use the inner proof and exact substitution of e on the right. That case needs no bound on the inner assignment. Literal results remain literal.

## From R to all sufficiently large cuts

This direction needs no F promise. Extract the R guard from a selected call as in the [original argument](route-a-sealed.md#what-a-typing-forces-on-the-open-program). It gives exact R typings Xᵢ:L by joining only at the input of B. Any R derivation also gives an R′ derivation, since at an exact application with nonvariable endpoint the shared domain has the required telescope by the chain calculation.

Track **chosen occurrences** through the [two stages of a suspension](route-a-sealed.md#from-the-call-to-a-cut). A reading is a fixed finite recipe using constructors, variables and those stages. It gives an open term at every sufficiently large n. A structural reading may ignore a whole machine. A selected first stage reads as Xᵢ and a second stage as the exposed program with calls at i+1. No reading is forced by appearance. The following facts do not use uniqueness.

1. Every reading filled with Wₙ converts to its concrete term. Each finite concrete reduction from a chosen reading projects to reductions to a new reading for all sufficiently large n. Inside a first stage ignore steps until the counter consumes the handler, then contract B twice and follow the exposed program steps. Inside the second follow the program and its neutral calls until supplying the last operand turns them into first stages. A selected suspension is an application, so a structural redex cannot hide its lambda there. Substitution copies or drops readings with their occurrences, including in annotations. The machine leaves use only Γ.
2. Induct on an R proof with readings of the subject and all declarations fixed. Produce **a reading of its actual assignment** and R′ proofs at that reading for all sufficiently large n. Lookup takes the given declaration reading. At a first stage use Xᵢ:L and the assignment path below L. At a second use the neutral projection of the actual R body proof under the counter binder, followed by exact **R** substitution of Xᵢ₊₁. Its assignment reads the body's instantiated assignment. Follow the remaining assignment path by step 1. For introduction use the chosen body assignment reading in projecting the product premise. Every assignment reduction uses step 1.
3. At application the actual R proof used **one identical term** U as product domain and argument assignment. The two induction results give readings Eₙ,Aₙ of that very U. At a variable endpoint there is no test. Otherwise the argument chain has a fixed d for all large n. Indeed varying Xᵢ always ends in a variable along its written chain. Take one such n. By R′ inversion Aₙ has d products ending at some literal p. Fill it and use raw confluence with U by step 1. Thus **U reduces to d products ending at p**. Project this one finite path from both readings by step 1. Products and literals can only be read structurally. Both therefore pass the terminal test at every sufficiently large depth. This uses confluence on the shared assignment itself, never on assignments inferred from convertible subjects. The output is a reading by substitution in the codomain.

All choices concern a finite proof and finitely many paths. Process declarations in order. This proves the forward implication at literals.

**Success persists at every greater depth.** A successful cut already supplied the open R guard. In Γ,g′:L it gives B(G[g′/g]):L exactly. Substitute this term for g in the cut proof. Its written chain ends at p, a variable. Thus any variable endpoint stays a variable endpoint. Other chains keep their d and the witnessing reductions substitute through. This proves the required special substitution by rule induction, extending it through every later declaration. The result is precisely the next cut. General substitution in R′ is unnecessary.

## Replay and limit

Run `python3.12 -B experiments/route-a-closure/rebuild.py` with Python 3.12.5.

* All 512 two-sort tables with 0:0, 000, 010 passed the rebuilt example in R. Both orientations failed direct R at depths 1–5 and passed R′ as subjects and declarations. The [game](../experiments/route-a-closure/demand.py) agreed on the cut subjects. The two invalid controls above show why the original promise matters.
* To require exactly m openings take 1:0 as well. Let A have m inputs 0 and output 0, vⱼ the projections, L = A→0, T the d-input arrow from 0 to 1, and G(g) = λv:A.v (g v₂) … (g vₘ) T. Under h:ΠX:0.X ask for h ((W₀ v₁)→0) (λx₁:0.…λx_d:0.0) at 0. Close with Πh. Each opening advances one projection until T. Earlier cuts stop at g vⱼ. The argument needs 0:1. With it, reduce the input of h's result to T and form each product of the argument type by 000, starting from 1:0. Without it even the original lacks this D typing in P. For m = 1–4 and d = 0–2 the 256 tables gave 2,304 early misses on real successes. At m and m+1 the direct R check on the original and both tests on the cut agreed on 3,072 yes and 3,072 no. The [dependent three-sort example](route-a-sealed.md#checks-and-limit) also passed with only the first call selected at depths 2–4.
* Enumerate raw callers through seven nodes with a free parameter, for L = 0 with G = 0→g and L = 0→0 with G = λv:0.0→g v. The [literal checker](../experiments/route-a-closure/audit.py) supplied R sortings before substitution in the full table for 969 cases, skipping 37,401 without that seed. Exact substitution gives the F promise. On both requested sorts across the 512 tables, depth two agreed with direct R on 566,516 yes and 425,740 no. No depth-one success disappeared. The two batch checks share syntax and inference code. These counts are regression checks.
* Limits per batch are 6–20 assignments per lambda and 40,000–120,000 queries, with 96 head steps and 24,000 nodes in bounded operations. The game allows 10–15 choices and 200,000 queries. The literal checker caps closure at 5,000 terms. Budget misses are unknown.

A finite unfolding may still contain other divergence. There is no uniform constant depth. Can an ordinary seed force an endless sequence of new terminal or product requests even when every application comparison has been removed?
