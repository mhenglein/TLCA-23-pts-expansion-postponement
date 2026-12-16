# Prior work and priority assessment for the paired-return counterexample

16 December 2026 · [Issue 144](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/144) · [Issue 139](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/139) · [Audited result](../reviews/paired-return-audit.md) · [Baseline `2f9a405`](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/2f9a4059c838d8634364f3beaff5a0b2c7caa43e) · [First survey](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/3166447bbe873225a4952e55d773c448a53fa4cc/notes/paired-return-prior-work.md) · [Extension base](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/fd05a35d2cdf6f746ec6de97e7449e3fdca50b50)

## Executive verdict

1. **Historical question.** I found no earlier proof or refutation of unrestricted expansion postponement (EP) for the traditional abstraction rule in the texts and public formalizations checked through 16 December 2026. I found no theorem there whose hypotheses imply the answer on $\lambda\star$, and no earlier example with the stronger property below. The search has limits. Priority remains open.
2. **Two results to distinguish.** In $\lambda\star$ there is one sort $\star$, one axiom $\star:\star$ and one rule $(\star,\star,\star)$. The [audited product](../reviews/paired-return-audit.md) satisfies $\vdash_D M:\star$. Even at zero steps it has **no** reduction-only type, so both permitted endings fail. The stronger result says that for **every** $m,T$ with $M\twoheadrightarrow_\beta m$, we have $\nvdash_R m:T$. There is a different closed seed $\vdash_R M_0:\star$ with $M_0\twoheadrightarrow_\beta M$ in six contractions. Ordinary subject reduction gives the positive judgment after embedding the seed in $D$. The [two-lambda example](paired-return-short.md) gives a separate ordinary proof for $Z:M$ and all reducts of $Z$. The audited Lean claim here concerns $M$. The following are mathematical consequences.
   - Unchecked EP fails in Pollack 1992 Conjecture 3.1, Poll 1998 Problem 5 and Barthe 1999 Open Problem 16.
   - Checked EP fails too. Forget each extra sorting proof to embed checked reduction in unchecked reduction. See Pollack 1994 Definition 4.11, Barthe 1999 Definition 15 and Barthe–Hatcliff–Sørensen 2001 Problem 59.
   - Weak subject reduction (WSR) fails directly for unchecked reduction on the seed. Checked EP already fails by the preceding inclusion. Pollack 1994 Lemma 4.12 gives WSR $\Rightarrow$ EP, so its contrapositive gives failure of checked WSR, without assuming a checked derivation of the seed.
   - Correctness of types (CT) for unchecked reduction fails even for a functional specification. See the short argument below and Poll 1998 Problem 6.
   - The specification is functional, weakly injective, injective, persistent, M-injective, full and semi-full. It also has DTP (Pollack 1992 Definition 4.3, Barthe 1999 Definitions 2 and 26–29 and Fact 30). Thus the semi-full remarks on pp. 274 and 280 and the TLCA sheet's injectivity remark cannot give the traditional result. The actual modified-rule theorems remain compatible.
3. **Earlier credit.** [Ruiz Jiménez, WFLP 2000](https://web.archive.org/web/20070216003722id_/http://www.dsic.upv.es:80/~wflp2000/paper26.ps.gz), file pp. 2 and 8, already identified the missing normalized codomain in Poll's substitution argument. This diagnoses a proof gap. It gives no counterexample to Poll's normalizing statement. See [the priority notice](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/139#issuecomment-7780166367).
4. **Song's criterion.** [Song 1997](https://jcst.ict.ac.cn/article/id/469), Theorem 2.4, p. 557, already proves for every specification that historical EP is equivalent to preserving sort assignments under subject reduction in the unchecked system. Song leaves the truth of those properties open. The audited six contractions refute both. The positive semi-full result (Lemma 4.8) changes abstraction. See the [source update](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/139#issuecomment-7781764949).
5. **Main limits.** The [ICALP preview](https://page-one.springer.com/pdf/preview/10.1007/3-540-45061-0_74) confirms a different left rule from the one used for the strict ENTCS counterexamples. ICALP pp. 958–968, the full Málaga theses and van Benthem Jutting–McKinna–Pollack 1994 remain unchecked.

---

## Comparison of formulations and rule dimensions

**Notation.** [The problem](../research/problem.md) and [rules](../formal/FrontierResearch/Rules.lean#L69-L94) use $\vdash_R$ for **unchecked** reduction-only typing. This is Pollack 1992, Song 1997, Poll 1998 and Barthe 1999's $\vdash_r$, and Pollack 1994's $\vdash_{\mathrm{RED}}$. Song 1997 p. 556, Barthe 1999 Definition 15 and Barthe–Hatcliff–Sørensen 2001 Definition 57 use uppercase $R$ for **checked** reduction. Like Pollack 1994, we write $\vdash_{\mathrm{red}}$ for this variant. It adds a premise $\Gamma\vdash_{\mathrm{red}} B:s$ for the destination of type reduction, so $\vdash_{\mathrm{red}}\subseteq\vdash_R$.

**Comparison test.** Keep the original context, subject and requested type. Check the direction of expansion, any sort check on the destination of reduction, the exact abstraction premise and the specification assumptions. Here $\twoheadrightarrow$ includes zero steps and reduction in annotations. Ordinary conversion in $D$ sorts the new type. Application in $R$ requires the actual product domain, and abstraction must sort the product at the actual body assignment, in $R$. See the [audit of presentations and weakening](../reviews/paired-return-audit.md#which-question-does-this-settle).

| Presentation / source | Context, subject, target | Final expansion / reduct direction | Reduction rule | Abstraction premise | Specification / normalization hypothesis | Verdict against $\lambda\star$ witness |
| --- | --- | --- | --- | --- | --- | --- |
| **Historical EP** ([problem.md](../research/problem.md), [Rules.lean](../formal/FrontierResearch/Rules.lean#L69-L94); Pollack 1992 Table 7 & Conj. 3.1; Pollack 1994 Def. 4.11 $\vdash_{\mathrm{RED}}$; Song 1997 Def. 1.2 & Thm. 2.4; Poll 1998 Def. 3 & Prob. 5; Barthe 1999 Def. 15 $\vdash_r$ & Prob. 16) | Same $\Gamma, m, A$ | $\Gamma \vdash_R m : A$ or $\exists B,s.\ \Gamma \vdash_R m : B \land \Gamma \vdash_R A : s \land A \twoheadrightarrow B$ (uniformly equivalent to $\exists B.\ A \twoheadrightarrow B \land \Gamma \vdash_R m : B$) | Unchecked: $\Gamma \vdash_R m : A \land A \twoheadrightarrow B \Rightarrow \Gamma \vdash_R m : B$ | Traditional: $\Gamma,x:A \vdash_R b : B$ and $\Gamma \vdash_R \Pi x:A.B : s$ in the **same** judgment | Arbitrary PTS (all $(S,\mathrm{Ax},\mathrm{Ru})$) | **Refuted by the closed product**. All its reducts lack any $\vdash_R$ type |
| **Checked-reduction EP** (Pollack 1994 §4.7 $\vdash_{\mathrm{red}}$; Song 1997 §5; Barthe 1999 Def. 15 checked $\vdash_R$ & Prob. 16; Barthe–Hatcliff–Sørensen 2001 Prob. 59) | Same $\Gamma, m, A$ | $\exists B.\ A \twoheadrightarrow B \land \Gamma \vdash_{\mathrm{red}} m : B$ | Checked: adds $\Gamma \vdash_{\mathrm{red}} B : s$ to reduction | Traditional product premise in $\vdash_{\mathrm{red}}$ | Arbitrary PTS | **Directly refuted** ($\vdash_{\mathrm{red}} \subseteq \vdash_R$) |
| **Adams's printed TLCA 23 rule** ([problem23.pdf](https://tlca.di.unito.it/opltlca/problem23.pdf), 4 Feb 2014) | Same $\Gamma, m, A$ | Prints $\Gamma \vdash m : B$, $\Gamma \vdash B : s$, $B \twoheadrightarrow A$ (arrows reversed; checks old $B$) | Unchecked reduction $A \twoheadrightarrow B$ | Traditional | Arbitrary PTS | Each printed expansion is a reduction (`Rules.printed_iff`). With printed inputs it can be erased throughout. With ordinary inputs [C001](../research/claims/C001.md) and $M$ refute this test |
| **Pollack semi-full systems** (1992 Tables 10–11, 1994 Ch. 5) | Same $\Gamma,m$, agreement up to conversion | Lemma 4.4 gives a convertible output | `SFTS` allows conversion. `SDSFTS` keeps a convertibility test at application | Domain sorting, $B$ not a topsort and a rule out of the domain sort in place of the product proof | Semi-full with decidable typed sorts (DTP) | **Different rule**. No recovery of Table 7's product premise |
| **Song's semi-full variant** (1997 Defs. 4.1–4.2, Lemma 4.8) | Same $\Gamma,m$, requested $A$ | $\exists B.\ A\twoheadrightarrow B \land \Gamma\vdash_{sf_r} m:B$ from ordinary typing | Unchecked | Sort the domain, check that its sort permits a rule and exclude a body type that is a top sort. No codomain sorting premise | Semi-full | **Rule mismatch**. Every $m$ with $M\twoheadrightarrow m$ has $m:\star$ here and has no traditional $R$ type |
| **Classification-based EP** (Barthe 1999 Fig. 3, Def. 22, Prop. 24, pp. 685–689; Appendix pp. 694–697) | Same $\Gamma, m$, type $A \twoheadrightarrow A'$ | $\Gamma \vdash_{\mathrm{cl}} m : A \Rightarrow \exists A'.\ \Gamma \vdash_{\mathrm{ep}} m : A' \land A \twoheadrightarrow A'$ | Unchecked reduction in $\vdash_{\mathrm{ep}}$ | **Classification-based**: $\Gamma,x:A \vdash_{\mathrm{ep}} b : B$ with side condition $\mathrm{elmt}(\Gamma \mid \lambda x:A.b)\downarrow$ (no product sorting premise; `(product)` also modified) | Injective PTSs (Prop. 24, with an extension suggested on p. 697), explicitly including $\lambda\star$ (pp. 690, 695) | **Rule mismatch**; compatible with our counterexample and proves Prop. 24 cannot transfer back to traditional abstraction on $\lambda\star$ |
| **Normalizing-types results** (Poll 1998 Thm. 12, BHS 2001 Thm. 60 and Cor. 61, [C017](../research/claims/C017.md)) | Same $\Gamma,m$ with a reduct of the assigned type | $A\twoheadrightarrow A'$ in Problem 5 | Unchecked (Poll, C017) or checked (BHS) | Traditional | Weakly normalizing assigned types (Poll's statement), strong normalization of types of the diagonal closure (BHS Cor. 61), system-wide weak normalization (C017 using an external theorem) | **Hypotheses fail** on $\lambda\star$. See the proof qualification under Poll below |
| **Delayed-typing EP** (Siles 2010 Fig. 2.7, Thm. 2.4.2, printed p. 53 / PDF p. 61; Coq `dn_typ_alt.v`) | Same $\Gamma, m$, type $A \twoheadrightarrow A'$ | $\Gamma \vdash m : A \Rightarrow \exists A'.\ A \twoheadrightarrow A' \land \Gamma \vdash_{d\,\mathrm{ep}} m : A'$ (ordinary natural-deduction premise; sequent version is Thm. 2.4.1, printed p. 51) | Unchecked reduction | **Delayed abstraction** ($\Pi r_d$): premises $\Gamma \vdash_{d\,\mathrm{ep}} A : s_1$, $\Gamma,x:A \vdash_{d\,\mathrm{ep}} M : B$, $\Gamma,x:A \vdash_{d\,\mathrm{ep}} B' : s_2$, $B' \twoheadrightarrow_\beta B$, $(s_1,s_2,s_3) \in \mathrm{Rel}$ | Arbitrary PTS | **Rule mismatch**; Siles explicitly notes (pp. 50–51, 54) that removing delay fails at Pollack's abstraction barrier |
| **Stratified / rank / parity-restricted EP** (`jiamo` 2026 `PTSExpansionLevels.lean`; this repo [C014](../research/claims/C014.md), [C034](../research/claims/C034.md), [C036](../research/claims/C036.md), [C045](../research/claims/C045.md), [C048](../research/claims/C048.md)) | Same $\Gamma, m, A$ | Historical EP | Unchecked $\vdash_R$ | Traditional | Level stratification, rank inequalities, or the odd-walk tests. Count domain edges. C045 excludes an odd closed walk reaching an active sort, C048 one reaching an active product result | **Hypothesis mismatch.** The singleton sort is active and a product result. Its domain self-loop is odd and $\star:\star$ violates stratification |
| **Thiré** (2019 Thm. 3.2 and 2020 Thm. 3.2.4) | Same $\Gamma,m$ with a reduct of the type | $A\twoheadrightarrow A'$ in the ordinary specialization | Level-indexed, with extra checks | Product premise retained | Level stability or well-structured derivations, respectively | No universal instantiation shown. The 2020 thesis still poses the general question |

### Tests for an indirect solution

* **Reduct versus final expansion.** The reduct statement follows by forgetting the final sort proof, or taking the reflexive path. Conversely, assume the reduct statement **uniformly**. Ordinary regularity either gives a bare sort, which cannot reduce and allows the direct ending, or gives $\Gamma\vdash_D A:s$. Applying the same statement to that judgment gives $\Gamma\vdash_R A:s$, since $s$ cannot reduce. This supplies the other premise of the final expansion. A single instance of inference need not supply this proof. See [`Repair.drop` and `Repair.finish`](../formal/FrontierResearch/Repair.lean#L8-L35).
* **WSR versus loss of all types.** For the seed, WSR would give some $\vdash_R M:T$ with $\star\twoheadrightarrow T$. Thus $T=\star$. The proof excludes **every** $T$, even after any further number of subject steps. A failure to preserve one particular assignment, or an infinite reduction of an ordinarily typed term, does not imply that exclusion.
* **CT without invoking a characterization.** Let $I=\lambda x:M_0.x$. Start, weakening and product formation using $\vdash_R M_0:\star$ give $\vdash_R I:\Pi x:M_0.M_0$. Reduce just the domain of this assigned type to obtain $\vdash_R I:\Pi x:M.M_0$. The new type is a product, not a sort. Sorting it in $R$ would require sorting $M$ by product generation (strip final type reductions in the empty context). This contradicts the zero-step exclusion. This consequence uses **unchecked** reduction. It is an ordinary deduction from the audited result, not a further kernel claim.

---

## Source-by-source review

This extends the [13 December source notes](../sources/README.md) and the [first 16 December survey](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/3166447bbe873225a4952e55d773c448a53fa4cc). The references below distinguish original text from publisher summaries, later citations and metadata. Digests identify the copies examined where available. Page numbers refer to printed pages unless stated otherwise.

### 1. Problem formulation and classical 1990s literature

1. **Randy Pollack (July 1992)**, *Typechecking in Pure Type Systems*, Informal Proceedings of the 1992 Workshop on Types for Proofs and Programs (Båstad, Sweden), pp. 271–288.
   - **Stable link:** [proc92.ps.gz](https://www.lfcs.inf.ed.ac.uk/research/types-bra/proc/proc92.ps.gz) (decompressed `proc.ps` SHA-256 `068beee9b6522e22cb0e32b280e0f88903949c71ab550c18d9698f356a3b7094`, matching [sources/sha256.txt](../sources/sha256.txt)).
   - **Checked locations:** Retraction (p. 271), §1.3 (p. 274), Table 5 (p. 276), Tables 6–7 & Conjecture 3.1 (pp. 279–280), §4 (pp. 283–287: Defs. 4.1–4.2 & Lemma 4.1 on p. 283; Table 10 `SFTS`, Def. 4.3, & Lemma 4.2 on p. 284; Lemmas 4.3–4.4 on pp. 285–286; Table 11 `SDSFTS` on p. 286).
   - **Scope.** On p. 271 Pollack retracts a functional-case claim after Erik Poll pointed out an error. In Table 6 `er-exp` the old assignment is $A$, the new one is $B$, and $B$ is sorted and reduces to $A$. The display omits the `er` subscripts on this rule. The proof of Lemma 3.1 uses the split system. Table 7 `r-lda` requires $\Gamma\vdash_r\Pi x:A.B:s$ in that very judgment. Conjecture 3.1 asks for $\Gamma\vdash_r M:A'$ with $A\twoheadrightarrow A'$ for every $\Gamma\vdash M:A$.
   - **Semi-full caveat.** Read the p. 274 sentence and p. 280 parenthesis alongside Tables 10–11. Table 10 changes the lambda premise and retains conversion. Lemma 4.4(2), p. 285, returns a `SDSFTS` type $A'$ **convertible** to $A$. The symbol is the conversion sign defined on p. 275 and used again in `sdsf-app`, distinct from the reduction sign in Table 7. The proof of (1) takes a common reduct at application. Neither (1) nor (2) constructs the `r-lda` product proof.
   - **Earlier negative example.** Example 3.2 (p. 282) uses a non-functional specification. In $[y:A]$, where $A=(\lambda x:\triangle.\star)\star$, the subject $\lambda z:\star.y$ is typable by `NSDTS` using $A\twoheadrightarrow\star$ but has no `SDTS` typing. Lemma 3.2(1) embeds `NSDTS` in `RTS`. Thus this example actually has a reduction-only type.
   - **Verdict.** The audited result refutes Conjecture 3.1 and any reading of the semi-full remarks that would give Table 7 EP on $\lambda\star$. It leaves the results for Tables 10–11 intact.
   - **Nearby checker.** Erik Poll, [*A Typechecker for Bijective Pure Type Systems*](https://pure.tue.nl/ws/files/1688613/9314435.pdf) (Eindhoven CSN 93/22, 1993), Definition 3.5 p. 9 and Definition 4.1, Theorem 4.2 and Corollary 4.3 pp. 10–11. The singleton table is bijective. The checker annotates assignments with a kind, checks the domain and combines sort data at abstraction. It tests convertibility in application and returns a type up to conversion. This avoids the traditional product obligation. The algorithm discussion on p. 11 additionally uses strong normalization of types.

2. **L. S. van Benthem Jutting, James McKinna, and Robert Pollack (1994)**, *Checking Algorithms for Pure Type Systems*, in *Types for Proofs and Programs (TYPES 1993)*, LNCS 806, pp. 19–61.
   - **Stable link:** [doi:10.1007/3-540-58085-9_71](https://doi.org/10.1007/3-540-58085-9_71) (Springer paywalled; verified bibliographic metadata via Crossref and citations in Pollack 1994, Poll 1998, Barthe 1999, Lengrand–Dyckhoff–McKinna 2011).
   - **Evidence available.** The [publisher summary](https://link.springer.com/chapter/10.1007/3-540-58085-9_71) describes checking algorithms. Poll (1998, p. 90) attributes equivalence of ordinary conversion with split reduction/expansion to their Lemma 16. Poll labels the work 1993, the workshop year. Use the 1994 LNCS imprint and publisher pagination. Compare Pollack 1994 pp. 87–88 and Barthe 1999 pp. 684 and 693 on the dependence on the rule set and on auxiliary abstraction premises.
   - **Verdict.** Splitting permits internal expansions. It supplies no bound of one outermost expansion. The cited results do not settle EP. The complete article was unavailable for independent inspection.

3. **Robert Pollack (1994)**, *The Theory of LEGO: A Proof Checker for the Extended Calculus of Constructions*, PhD thesis, University of Edinburgh (CST-115-94 / ECS-LFCS-94-302).
   - **Stable link:** [Edinburgh Research Archive PDF](https://era.ed.ac.uk/bitstream/handle/1842/504/Pollack_pdf?isAllowed=y&sequence=2) (SHA-256 `8b988e5eab9baf96199c2ce9f7dd824bec828cff74d92c7fdee1dcfe8c318a38`, matching [sources/sha256.txt](../sources/sha256.txt)).
   - **Checked locations:** §4.7 (printed pp. 87–92, PDF pp. 98–103): checked `TRED` / $\vdash_{\mathrm{red}}$ (p. 87), Example 4.10 & unchecked `TRED`/`TEXP` / $\vdash_{\mathrm{RED}}$ (pp. 88–89), Definition 4.11 & observations (p. 89), Lemma 4.12 (p. 90), Lemma 4.13 & Footnote 4 (pp. 91–92); Chapter 5 on semi-full PTSs (printed pp. 93–129, PDF pp. 104–140; §5.1 printed pp. 93–117, PDF pp. 104–128).
   - **Exact hypotheses & content:** Distinguishes checked reduction $\vdash_{\mathrm{red}}$ from unchecked reduction $\vdash_{\mathrm{RED}}$. **Example 4.10** shows $\vdash_{\mathrm{red}}$ (p. 88) — and explicitly also $\vdash_{\mathrm{RED}}$ (p. 89) — lacks *exact* subject reduction even in CC: in $G = [A:\star][F:\Pi Y:\star.Y]$, writing $I = \lambda X:\star.X$, $G \vdash_{\mathrm{red}} F(I\,A) : (I\,A)$ is derivable, whereas contracting the subject gives $F\,A$, whose only $\vdash_{\mathrm{red}}$-type is $A$. Pollack immediately asks whether $\vdash_{\mathrm{red}}$ satisfies *weak* SR (p. 88), shows EP $\Rightarrow$ weak SR in the observations after Definition 4.11 (p. 89) and weak SR $\Rightarrow$ EP in Lemma 4.12 (p. 90) for both $\vdash_{\mathrm{red}}$ and $\vdash_{\mathrm{RED}}$, and explains why his 1992 Båstad claim failed (Footnote 4, p. 91: $\vdash_{\mathrm{red}}$ has type correctness while $\vdash_{\mathrm{RED}}$ has predicate reduction, and neither obviously has both). Lemma 4.13 requires functionality, predicate reduction, `decideTypedsort` and `decideTypedsort_type_correctness` together. Chapter 5 uses a modified semi-full system.
   - **Verdict.** Example 4.10 still has a typed reduct at a reduct of the old type. The paired-return product defeats Definition 4.11 for both relations. In the [audit](../reviews/paired-return-audit.md), `SeedProof.checked` certifies an **unchecked-rule** derivation. The word `checked` there refers to proof checking.
   - **Attribution.** On p. 7 (PDF p. 18) Pollack recalls Henk Barendregt asking the question in 1990. This predates the 1992 public formulation. See also §4.7 p. 87, and Gutiérrez and Ruiz 2003 p. 115. The sources differ about the month. Use the year with attribution.
   - **Later formalization.** McKinna and Pollack, [*Some Lambda Calculus and Type Theory Formalized*](https://tidsskrift.dk/brics/article/download/19272/16899#page=30), BRICS RS-97-51 (1997), §4.1 p. 28, still pose EP. Their abstract conversion for subject reduction must include β-conversion and satisfy a contravariant product condition. Directed reduction does not contain expansion. Their subject expansion statement (p. 40) concerns changing the subject, a different test.

4. **Fangmin Song (November 1997)**, *The expansion postponement in Pure Type Systems*, Journal of Computer Science and Technology 12(6), pp. 555–563.
   - **Original inspected.** [JCST article and PDF link](https://jcst.ict.ac.cn/article/id/469), [issue](https://jcst.ict.ac.cn/en/article/1997/6), [DOI](https://doi.org/10.1007/BF02947207). All nine printed pages, SHA-256 `ae0a5311b5f673456bbfe727c9f07518b3531f8840598ea63ad31ef1fd22d219`. Page 555 records receipt on 23 January 1996 and revision on 3 February 1997. These are editorial dates. Page 556 explicitly leaves EP open.
   - **Rule match.** Definitions 1.1–1.2, pp. 555–556, allow arbitrary axiom and rule relations. Weakening keeps an arbitrary judgment. Conversion sorts the destination. Abstraction checks $A:s_1$, $b:B$ and $B:s_2$ (last two under $x:A$) with a rule $(s_1,s_2,s_3)$. Formation packages these sort checks into the traditional product premise. Product generation unpacks it (Lemma 3.4(3), p. 558, for $r$). Write $r$ for Song's unchecked system, this project's $R$, and $R_c$ for Song's uppercase checked system. Both keep application at the exact domain. The expansion on p. 556 checks the new type $B'$ and requires $B'\twoheadrightarrow B$.
   - **Theorem 2.4, p. 557.** For each specification the following two universal statements are equivalent. EP takes **ordinary** $\Gamma\vdash_D a:A$ to some $\Gamma\vdash_r a:A_0$ with $A\twoheadrightarrow A_0$. As a universal property this is equivalent to allowing a direct ending or one final expansion, by the regularity argument above. SR (Definition 2.1) takes $\Gamma\vdash_r A:s$ and $A\twoheadrightarrow B$ to $\Gamma\vdash_r B:s$ for a **sort** $s$. This tests sort assignments alone. Iterating a one-step version gives this same statement.
   - **Proof check.** Lemma 2.2 embeds $r$ into ordinary typing and uses ordinary subject reduction. Applying EP at target $s$ keeps $s$ because no sort reduces. Conversely Lemma 2.3 inducts on ordinary typing. In application, join the inferred domain and argument type by confluence and reduce both assignments to match. Conversion also uses a join. Only abstraction needs SR. In $\Gamma,x:A$ it carries $B:s_2$ to $B':s_2$ for the inferred $b:B'$ with $B\twoheadrightarrow B'$. This retains the very same product rule without any functionality assumption. Compare [ordinary reduction and soundness](../formal/FrontierResearch/Subject.lean#L127-L142) and [the sufficient product condition](../formal/FrontierResearch/Repair.lean#L121-L139). Applying SR to the product itself along $\Pi x:A.B\twoheadrightarrow\Pi x:A.C$ supplies $F=C,t=s$ there.
   - **Correctness of types.** COR means every assigned type is a sort or can itself be assigned a sort in that context and relation. Lemma 3.6 (pp. 558–559) gives SR $\Rightarrow$ COR for $r$. Song credits Pollack for COR $\Rightarrow$ EP for functional systems (Theorem 2.5, pp. 557–558). Theorem 3.8 (p. 559) equates all three in this case. Lemma 4.6 and Corollary 4.7 (p. 560) do so for semi-full systems. In Definition 1.3, semi-fullness requires each active first sort to admit every second sort with **some** output. The singleton table is both functional and semi-full. Here $\vdash_r M_0:\star$ and $M_0\twoheadrightarrow M$ contradict SR since $M$ has no $r$ type. The identity argument above separately contradicts COR. The six-step path suffices without locating the first failing step.
   - **Control for Corollary 3.5 and Discussion 3.9 (pp. 558–559).** Put $T=(\lambda t:\star.\star)\,\star$, so $T\to\star$. In $x:\star$, variable generation excludes $x:T$ in $r$ because $\star$ cannot reduce to $T$. But $x:\star$ and $T:\star$ both hold in $r$ there, so one final expansion restores $x:T$. Likewise $\lambda x:\star.x$ at $\Pi x:T.\star$ can end by expansion from $\Pi x:\star.\star$. The requested product is sortable in $r$. Exact assignment failure does not refute EP. The corollary's argument uses the absence of a reduction back from $A'$ to $A$. In these tests $A'=\star$ is normal. We do not infer absence of a return path solely from $A\to A'$.
   - **What is unconditional for semi-full systems?** In Definitions 4.1–4.2 (p. 559), the modified abstraction needs the domain sort $s_1$, a rule with first input $s_1$ and the body judgment. The body type $B$ must either be outside the set of sorts or have an outgoing axiom. There is no $B:s_2$ premise. Write $sf_r$ for this version with unchecked reduction. Lemmas 4.3–4.5 distinguish equivalence with conversion from equivalence after deleting it. Lemma 4.8 (p. 560, crediting an earlier mention by Pollack) proves EP for $sf_r$. Theorem 4.9 equates EP for $r$ with $r=sf_r$. Theorem 4.10 and Corollary 4.11 (pp. 560–562) concern subject and context reduction, SR and COR for $sf_r$. In 4.10(II), p. 561, $A'$ appears without a premise relating it to $A$. The weakening case keeps the subject fixed. The separation below uses Lemma 4.8 alone for the positive direction.
   - **Checked reduction.** On p. 556 the rule for $R_c$ also requires the reduced type to be sorted in $R_c$. The checked part of Lemma 5.1 and Lemmas 5.5–5.8 (pp. 562–563) give COR for $R_c$, inclusion in $r$, and conditions for equality. On a semi-full table $R_c=sf_{R_c}$, where the latter uses modified abstraction and checked reduction. In the reverse direction induct on derivations. For abstraction use checked COR on the translated body if its type is not a sort, or the outgoing axiom if it is. Semi-fullness supplies a rule for that sort. Theorem 5.9 equates checked EP and checked SR. Lemma 5.10 and Theorems 5.11–5.12 give sufficient conditions for traditional unchecked EP. The five semi-full tests on p. 563 all fail here by contraposition (EP or SR for either checked system, or $r=R_c$). The final remark leaves the checked analogue of Theorem 4.10 open.
   - **Deductions on the singleton table.** As relations on judgments, $R_c=sf_{R_c}\subsetneq r\subsetneq sf_r$. For the first strict inclusion use the identity assignment $I:\Pi x:M.M_0$ above. Checked COR would sort this product and hence sort $M$ after forgetting the checks. Checked COR follows independently by induction. Checked reduction supplies its own destination sort. In application the induction hypothesis sorts the function's product, so generation sorts its codomain under the binder. Substitute the argument into that judgment. Checked substitution follows by induction on typing since substitution preserves reduction and both premises of the checked rule. For the second inclusion use Lemma 4.4. For **each** $M\twoheadrightarrow m$, ordinary subject reduction gives $\vdash_D m:\star$. Lemma 4.8 then gives $\vdash_{sf_r}m:\star$ by rigidity of $\star$, while $\nvdash_r m:T$ for every $T$. These are mathematical deductions from Song and the audit, not additional Lean results. No checked typing of the seed is assumed.
   - **Separate printing issue.** On p. 562 the displayed `Exp*` checks the **old** $B:s$ with $B'\twoheadrightarrow B$. Read literally, this obstructs Theorem 5.4 for the full starred calculus. Put $U=(\lambda t:\star.\star)\,(\star\,\star)$. Then $U\twoheadrightarrow\star$, so two copies of the axiom give $\vdash_*\star:U$ by that display. Ordinary regularity would require $U$ to be sortable. In either ordinary or starred typing, strip the final type changes on $U$. Application would require typing $\star\,\star$, hence assigning a product to $\star$. Every assignment to the bare sort starts from the axiom and preserves β-convertibility of its type to $\star$. By confluence no product is convertible to $\star$. Thus even the starred COR assertion in Lemma 5.1 fails under that literal reading. This check concerns the printed premise only. Section 5 deletes `Exp*` in $R_c$. Neither the p. 556 expansion nor the reversed TLCA arrow has this combination of check and direction.
   - **Verdict.** Credit Song with the general criterion and the semi-full comparison. The paper supplies neither a proof of traditional EP for arbitrary systems nor a failing instance of the criterion. Its exact-assignment examples do not show loss of all reduction-only types.

5. **Erik Poll (January 1998)**, *Expansion postponement for normalising pure type systems*, Journal of Functional Programming 8(1), pp. 89–96.
   - **Stable link:** [doi:10.1017/S095679689700292X](https://doi.org/10.1017/S095679689700292X); [Kent author PDF](https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf) (SHA-256 `a11e4ef0159c663ef4a7f07dc73ae2ac37493fdfbe455e6ae21a55da88764779`) and [JFP PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7012C229AB8920E2241988163C817B51/S095679689700292Xa.pdf/div-class-title-expansion-postponement-for-normalising-pure-type-systems-div.pdf) (SHA-256 `80f687737e932f04e334849460a0044407578eec09278e7b6189dc9c54250c21`).
   - **Checked locations:** Definitions 1 & 3, Theorem 2, Open Problems 5 & 6 (author pp. 2–4, JFP pp. 90–92); Definition 7 ($\vdash_{\mathrm{nf}}$), Lemma 10, Theorems 11–12, Corollary 13 (author pp. 4–6, JFP pp. 92–94); Definition 14 ($\vdash_{\mathrm{sd}}$) & Theorem 15 (author p. 7, JFP p. 95); Open Problem 16 (author p. 8, JFP p. 96).
   - **Statement.** The display on p. 89 and Definition 1 on pp. 90–91 sort the new type, which reduces to the old one. Definition 3 and Problem 5 ask for $\Gamma\vdash_r a:A'$ with $A\twoheadrightarrow A'$ from $\Gamma\vdash a:A$, with unchecked reduction and the traditional product premise. Problem 6 gives WSR and CT and reports equivalence of EP to WSR in general and to CT in functional PTSs. See the direct tests above. Problem 16 concerns a further syntax-directed restriction.
   - **Proof qualification.** Theorem 12 states that every ordinary assignment yields an `nf` assignment at the normal form of its type, assuming **every assigned type** has a β-normal form. Theorems 8 and 12 would therefore give $A\twoheadrightarrow A'$ as in Problem 5. Corollary 13 prints the opposite arrow in both copies. Lemma 10's substitution sketch does not explain how to sort $\Pi y:C\sigma.\mathrm{nf}(B\sigma)$ from a derivation sorting $\Pi y:C\sigma.B\sigma$ in the normalized system, ahead of subject reduction in Theorem 11. This is a gap in the sketch, not a disproof of Theorem 12. **Credit Ruiz Jiménez (WFLP 2000), file pp. 2 and 8, for identifying this obstruction in print.** See item 8 below, [the later premise analysis](../sources/README.md#a-product-premise-in-polls-proof) and the Lean developments below. Thiré 2020 §3.5 p. 99 also mentions an error without identifying the precise step.
   - **Verdict.** The witness answers Problems 5 and 6 negatively in the generality asked. The normalization assumption excludes $\lambda\star$. [C017](../research/claims/C017.md) gives an independent conditional route for weakly normalizing systems. Its external normalization step is separate from the Lean implication.

6. **Paula Severi (May 1998)**, *Type Inference for Pure Type Systems*, Information and Computation 143(1), pp. 1–23 (and 1996 Eindhoven PhD thesis, [doi:10.6100/IR461540](https://doi.org/10.6100/IR461540)).
   - **Sources.** [Journal record](https://doi.org/10.1006/inco.1998.2708), [author index](https://www.cs.le.ac.uk/people/ps56/publications.xml), [author PostScript](https://www.cs.le.ac.uk/people/ps56/jic98ii.ps) (26 pages, SHA-256 `c6cbef0facde6b5d87de23b9b55e0c3c3e162a5aadc32c8a587f5c319df34f92`) and [1996 thesis](https://pure.tue.nl/ws/files/1406954/461540.pdf), Definitions 10.2.1–2, Theorem 10.3.9 and §10.7. Page references below use the author's article, whose pagination differs from the journal.
   - **Scope.** Definition 2.5 p. 3 drops the product check. Theorem 3.9 p. 5 is weak subject reduction in this weakened system with conversion. Definition 6.1 pp. 19–20 gives a syntax-directed weak relation with a convertibility test at application. Definition 6.5 p. 21 brings the product check back using that **other relation**. Theorem 6.6 assumes a singly sorted specification for soundness. Theorem 6.7 gives completeness up to β-conversion.
   - **Verdict.** Even when the specification is singly sorted, these premises supply neither the same-judgment product proof nor a directed output guarantee. Compare Barthe 1999 §6.2 p. 693.

7. **Gilles Barthe (November 1999)**, *Type-checking injective pure type systems*, Journal of Functional Programming 9(6), pp. 675–698. (Note: the TLCA 23 sheet misprints the year as 1998.)
   - **Stable link:** [doi:10.1017/S0956796899003573](https://doi.org/10.1017/S0956796899003573); [Cambridge PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7F96FF1C8E04E3C4932AA574FFBD219A/S0956796899003573a.pdf/div-class-title-type-checking-injective-pure-type-systems-div.pdf) (SHA-256 `02f7a0839e34ae69c43772aa98d0a5cd60c6ff513985bee824fc9f3982cc0f47`, matching [sources/sha256.txt](../sources/sha256.txt)).
   - **Checked locations:** Abstract (p. 675), §2 Definition 2 (p. 677), §3.2 Definition 15 & Open Problem 16 (p. 684), §4 Figure 3 ($\vdash_{\mathrm{cl}}$) & Proposition 18 (pp. 685–686), §5.2 Definition 22 ($\vdash_{\mathrm{ep}}$) & Proposition 24 (p. 689), §6.1 specification $\ast$ and Definitions 26–28 (pp. 690–691; Fig. 6 p. 692), Appendix pp. 694–697 (Definition 29 p. 694, Fact 30 p. 695, Proposition 32 pp. 696–697, M-injective EP remark p. 697).
   - **Scope.** Definition 15 and Open Problem 16 distinguish both traditional reduction relations. In Figure 3 the body judgment and the side condition $\mathrm{elmt}(\Gamma\mid\lambda x:A.b)\downarrow$ replace the ordinary abstraction premises. The product rule also uses a classifier. For injective specifications Proposition 18 equates full judgments. Definition 22 then replaces conversion by reduction **in Figure 3**, and Proposition 24 proves EP there. Equality of full judgments does not show equality after removing a rule. See Barthe's discussion on p. 684. The paper displays the one-sort specification on p. 690 and verifies its injectivity on p. 695. Proposition 32 treats the full modified relation for M-injective systems. The closing paragraph on p. 697 only **suggests** extending Propositions 21 and 24 to suitably modified relations.
   - **Verdict.** On $\lambda\star$, Propositions 18 and 24 applied to $\vdash_D M:\star$ give a classification-based reduction-only derivation at $\star$ (a sort cannot reduce). The audit excludes every traditional $R$ type for that very subject. This separates the two systems on the same input.
   - **Related 1998 result.** Barthe's [*The semi-full closure of Pure Type Systems*](https://doi.org/10.1007/BFb0055781), MFCS 1998, pp. 316–325, is a distinct publication. Its abstract describes a conservative extension for functional PTSs and preservation of weak normalization. Barthe's own 1999 comparison on p. 693 places this approach among systems with an auxiliary relation at abstraction. This evidence concerns the full judgments and checking algorithm. I did not verify the full 1998 text.

### 2. Post-1999 developments: induction principles, sequent calculi, delayed typing, and TLCA 23

8. **Blas C. Ruiz Jiménez (2000)**, *Expansion Postponement Problem for Pure Type Systems with Universes*, WFLP 2000, pp. 210–224; and *Sistemas de Tipos Puros Extendidos y con Tipos en Forma Normal*, VII APPIA-GULP-PRODE (2000).
   - **Sources.** [DBLP record, pp. 210–224](https://dblp.org/rec/conf/wflp/Ruiz-Gimenez00), [archived WFLP PostScript](https://web.archive.org/web/20070216003722id_/http://www.dsic.upv.es:80/~wflp2000/paper26.ps.gz) (3 July 2000 file, September workshop, capture 16 February 2007). SHA-256 `247a79c38ca3f4a4e8acbbc6d82c8d149858ecb6401023ada63fcedbd0033dda` compressed and `8a2a144d461a5110939cef7abbaa82c2c194f8082b6e173ac0fa57ab5c77df64` decompressed. The paper itself prints Ruiz Jiménez. DBLP indexes this item under Ruiz-Giménez. Pointers below count the 15 file pages from one. Compare [the 1999 Málaga thesis record](https://dialnet.unirioja.es/servlet/tesis?codigo=8612) and the **distinct** [APPIA-GULP-PRODE 2000 abstract](https://www.programmazionelogica.it/2000/12/xv-vii-appia-gulp-prode-2000-la-habana-cuba/#009), which links completeness to an induction principle.
   - **Exact match on the question.** File pp. 1–3 replace β-conversion by unchecked reduction. Expansion checks the new type and it reduces to the old. Empty $\gamma$ and no sum rules recover an ordinary PTS. Figure 1 p. 4 checks the actual domain and body assignment at compatible sorts in the same relation. This is the traditional product premise written out. Lemma 2 p. 5 gives equivalence of EP and weak subject reduction for systems without sums. This supplies no unconditional WSR. The variant just below Lemma 2 allows a product with components reducing to the required ones. The author flags the missing transfer back to the original rule.
   - **A priority point about Poll.** Page 2 calls the proof of [8] incomplete. Reference [8] on p. 14 is Poll 1998. On file p. 8 (proceedings p. 217), just before Lemma 8, Ruiz writes out the two induction results for substitution and the missing normalized codomain in the product premise. Thus the specific objection to the substitution argument predates recent formal work. Compare Lemmas 5–6 p. 7 and the modified abstraction of §4.1 p. 9.
   - **Apparent positive overlap.** The introduction and Lemma 7 mention semi-full, accumulative systems with $P\gamma$ or the stated weak $\gamma$ subject property. Read Lemma 7 under the **standing normalizing-types restriction at the start of §4, file p. 6 (proceedings p. 215)**. At empty $\gamma$ the one-sort table passes the structural tests and the hierarchy condition is vacuous, but normalization fails by the argument under BHS below. The proof uses normalized typing. Lemma 8 is conditional on correctness of types for that typing relation (with UNI, which the author notes holds for PTSs). Conjecture 10 p. 9 asks for the missing implication from EP to completeness of normalized typing. Theorem 14 p. 13 relates that completeness to a cut-elimination statement for systems without sums. It does not prove unconditional cut elimination or equivalence of EP and cut elimination. The conclusion on pp. 13–14 still leaves general EP open.
   - **Related work in 2001.** Barthe and Ruiz Jiménez, [*Tipos principales y cierre semi-completo para sistemas de tipos puros extendidos*](https://dblp.uni-trier.de/db/conf/agp/agp2001.html#BartheJ01), APPIA-GULP-PRODE 2001, pp. 149–163, marked work in progress. [Programme](https://web.archive.org/web/20060508043457id_/http://www.di.uevora.pt:80/~agp01/accepted.html) and [15-page proceedings PDF](https://web.archive.org/web/20040330204901id_/http://www.di.uevora.pt:80/~agp01/finals/22.pdf) (September 2001, archived 30 March 2004, SHA-256 `3ace529b07fe9a42dc1ae62b475f6c97d0f375e9b6e20a3998fade041bf59f56`). The display on file p. 3 repeats $A'$ on both sides of the arrow. Definition 2.1 on p. 5 uses the original $A$ reducing to the output $A'$. Figure 1 p. 4 checks both constituents of the product with the corresponding rule.
   - **Scope of the extension.** Theorem 4.7 p. 12 assumes $S^\partial\gamma$ or $P\gamma$ and principal types in the closure. Its conservativity conclusions allow reducts of the subject and type. Part (1) also allows a reduced context and requires the additional predicate $??^\omega_\Gamma a$ defined just after Lemma 4.6 on p. 12. Part (2) keeps the context under a correctness-of-type hypothesis. Neither gives fixed-subject $R$ typing. Section 5 p. 14 cites a normalizing semi-full result in [4] and makes the broader route conditional on normalization passing to the closure. The authors conjecture that preservation. Their [4] on p. 15 is a **separate** June 2001 work in preparation. The paper gives no non-normalizing instance of the historical result.

9. **Gilles Barthe, John Hatcliff, and Morten Heine B. Sørensen (September 2001)**, *An induction principle for pure type systems*, Theoretical Computer Science 266(1–2), pp. 773–818.
   - **Stable link:** [doi:10.1016/S0304-3975(00)00373-X](https://doi.org/10.1016/S0304-3975%2800%2900373-X) (recorded and inspected earlier in [sources/README.md](../sources/README.md#limits-of-related-results)). See also the [article text](https://www.academia.edu/86947901/An_induction_principle_for_pure_type_systems), pp. 805–809.
   - **Scope.** Definition 57 and Lemma 58 separate checked and lax reduction. Problem 59 asks about both. Theorem 60 obtains the checked judgment at the normal form of the type assuming weak normalization of types **and** the corresponding conclusion on all smaller context/term pairs in the authors' predecessor relation. Corollary 61 uses Theorem 19 under strong normalization of types of the **diagonal closure** (Definition 6, p. 778). See also Proposition 48 and Open Question 49, pp. 799–800.
   - **Direct test of the hypothesis.** The diagonal closure adds nothing here because $(\star,\star,\star)$ is already present. For the annotated family of Barthe–Coquand Definition 11 and Proposition 16 below, take $\Gamma=(f:\star\to\star)$ and $T_i=Y_i\,\star\,f$. Then $\Gamma\vdash_D T_i:\star$ and $T_i=_\beta f\,T_{i+1}$. If $T_i$ had a normal form $N_i$, confluence and the variable head $f$ would give $N_i=f\,N_{i+1}$ with $T_{i+1}\twoheadrightarrow N_{i+1}$ normal. This would give an infinite descent through proper subterms. By start with fresh $x$, $\Gamma,x:T_0\vdash_D x:T_0$. Thus an assigned type has no β-normal form.

10. **Francisco Gutiérrez and Blas C. Ruiz (2002–2003)**
    - *Order Functional Pure Type Systems*, ENTCS 76 (2002), pp. 162–177, [doi:10.1016/S1571-0661(04)80792-8](https://doi.org/10.1016/S1571-0661%2804%2980792-8).
    - *A Cut-Free Sequent Calculus for Pure Type Systems Verifying the Structural Rules of Gentzen/Kleene*, LOPSTR 2002, LNCS 2664 (2003), pp. 17–31, [doi:10.1007/3-540-45013-0_2](https://doi.org/10.1007/3-540-45013-0_2).
    - *Cut Elimination in a Class of Sequent Calculi for Pure Type Systems*, ENTCS 84 (2003), pp. 105–116, [doi:10.1016/S1571-0661(04)80848-X](https://doi.org/10.1016/S1571-0661%2804%2980848-X).
    - *Expansion Postponement via Cut Elimination in Sequent Calculi for Pure Type Systems*, ICALP 2003, LNCS 2719 (2003), pp. 956–968, [doi:10.1007/3-540-45061-0_74](https://doi.org/10.1007/3-540-45061-0_74).
    - **Order and kernel.** [ENTCS 76](https://www.academia.edu/89922949/Order_Functional_Pure_Type_Systems), Definition 1.1 and §5 pp. 174–175. The fixed nonzero gap for axiom orders excludes $\star:\star$. The EP argument discussed there uses a normalizing functional kernel. References [5] (Barthe–Ruiz on semi-full closure for normalizing PTSs, listed as forthcoming) and [12] (functional-kernel report) remain bibliographic leads.
    - **Which cut?** [LOPSTR](https://www.academia.edu/69370344/A_Cut_Free_Sequent_Calculus_for_Pure_Type_Systems_Verifying_the_Structural_Rules_of_Gentzen_Kleene), Definition 1 p. 18, Figure 2 p. 22 and conclusion pp. 29–30, and the [ENTCS 84 paper](https://www.researchgate.net/profile/Francisco-Gutierrez-12/publication/220367916_Cut_Elimination_in_a_Class_of_Sequent_Calculi_for_Pure_Type_Systems/links/54e5fa5d0cf2bff5a4f1ea2b/Cut-Elimination-in-a-Class-of-Sequent-Calculi-for-Pure-Type-Systems.pdf#page=6), Definition 3.1 pp. 108–109, Theorem 3.3 p. 109 and §4 p. 110. The latter equates the **full** systems $N$ and $K$. Its cut elimination (CE) requires that ordinary judgments with context, term **and** type in β-normal form have a cut-free $K_{cf}$ proof. On p. 115 the authors distinguish weak CE for the version allowing β-equality in the left rule. None of these statements identifies $K_{cf}$ with $R$.
    - **Positive CE results.** For normalizing $K_{cf}$, Theorem 4.2 p. 111 characterizes CE by admissibility of application to a variable (`AplVar`). Theorems 5.2 and 5.4 p. 112 treat normalizing Π-independent and normalizing three-order systems. Theorem 5.5 p. 113 uses normalization of $K_{cf}$ and ALG, which forbids an axiom targeting the second input of a product rule. See Corollary 5.6 p. 114. The one-sort table fails ALG, and $\Pi x:\star.x$ already violates Π-independence.
    - **An earlier negative example in the same table.** Both SIM and SIM′ on [pp. 114–115](https://www.researchgate.net/profile/Francisco-Gutierrez-12/publication/220367916_Cut_Elimination_in_a_Class_of_Sequent_Calculi_for_Pure_Type_Systems/links/54e5fa5d0cf2bff5a4f1ea2b/Cut-Elimination-in-a-Class-of-Sequent-Calculi-for-Pure-Type-Systems.pdf#page=10) admit the all-$\star$ instance. For SIM take the empty prefix and $Q=s=\star$. In $w:\star,v:\star,y:\Pi z:(\star\to\star).z\,v$, take $a=\lambda t:\star.w$. The authors' $y\,a:w$ fails their strict cut-free test. On p. 115 they use Corollary 3.6 ($Q\equiv B[z:=a]$) with Lemma 3.4(i) to rule out CE. Here $B[z:=a]=a\,v$ has a redex. See §6 on the same page for the separate rule obtained by allowing β-equality. In contrast, **traditional** $R$ sorts both domains and the product for $a$, derives $a:\star\to\star$ and $y\,a:a\,v$, and reduces the assigned type to $w$. For SIM′ take $w:\star,v:w,f:w\to\star,y:\Pi z:(w\to w).f(z\,v)$ and $a=\lambda t:w.v$. Then $R$ derives $y\,a:f(a\,v)$ and reduces that type to $f\,v$. Neither subject needs to reduce. Both examples therefore pass the direct historical ending.
    - **What the original ICALP pages establish.** [Springer preview, pp. 956–957](https://page-one.springer.com/pdf/preview/10.1007/3-540-45061-0_74), SHA-256 `fe90df7fca0d879e62acacf40f4340f04c93f24b00a27b37bda896f401bf66d7`. Page 956 describes EP as open. Page 957 replaces application in $\mathcal N$ by a left rule $(K)$ and cut, then deletes cut to define $\mathcal K^{cf}$. The authors discuss CE for normalized derivations and announce **CE implies EP**. Their displayed $\vdash_r$ rule reduces the assigned type without a sort premise and leaves context and subject fixed. The preview ends there. The [chapter record and references](https://link.springer.com/chapter/10.1007/3-540-45061-0_74) identify [12] as their May 2002 technical report 06/02. The numbering changes across papers. ENTCS [12] is ICALP itself. Both ICALP [12] and LOPSTR [18] point to the technical report.
    - **The guards differ.** ICALP p. 957 permits $S=_\beta B[z:=a]$. In the [ENTCS publisher text](https://www.sciencedirect.com/science/article/pii/S157106610480848X), p. 106, $S\equiv B[z:=a]$ uses α-conversion. Section 6, p. 115, calls the β version weak CE and refers to LOPSTR as [11]. LOPSTR Definition 1, p. 18, and Figure 2, p. 22, indeed use the β guard. Its conclusion on p. 30 attributes the CE-to-EP argument via inference of normal types to [18]. The [TLCA entry](https://tlca.di.unito.it/opltlca/opltlcasu30.html) cites ENTCS, whose §6 in turn cites ICALP for that implication.
    - **A cut-free derivation in LOPSTR.** Use Figure 2 with cut deleted. Its axiom, variable, weakening on sorts and variables, product and abstraction rules suffice with $(K)$. With $y:\Pi z:A.B$ in $\Gamma$, take $\Delta$ empty, $x$ fresh, $c=x$, $C=S$ in $(K)$. Given $\Gamma\vdash a:A$ and $\Gamma\vdash S:s_S$ for some sort $s_S$, the variable rule uses the latter to give $\Gamma,x:S\vdash x:S$. Substitution into the conclusion gives $\Gamma\vdash y\,a:S$ if $S=_\beta B[z:=a]$. The sorting premise justifies the fresh declaration.
    - **SIM and SIM′ in the singleton table.** Here $s_S=\star$. For SIM above, first use this instance for $z\,v:\star$ under $z:\star\to\star$. Form the product for $y$ and type $a$ by abstraction. Now take $S=w$ using $w:\star$ and $a\,v\to w$. For SIM′, use the same instance to get $z\,v:w$ under $z:w\to w$, then $f(z\,v):\star$. Form the product for $y$. In the full context including $y$, derive $f\,v:\star$ afresh with $(K)$ and type the second $a$ by abstraction. Take $S=f\,v$ since $f(a\,v)\to f\,v$. In both examples form the abstraction's product in the final context. Only sorts and variables need weakening. In each final step the sides are β-equal but not α-equal. This proves the two judgments in the LOPSTR calculus. It also tests the rule on ICALP p. 957, conditional there on the other rules being available.
    - **What the examples separate.** Compare ENTCS Figure 1 with application replaced as on p. 106 and LOPSTR Figure 2. With cut deleted from both, the other rules agree. Each strict derivation embeds rule by rule since α-equivalence implies β-equality. The two normal judgments rule out inclusion in the reverse direction. A separation at individual judgments does not decide the converse implication between the system-wide CE properties.
    - **Direction of implication.** Compare the [2003 Málaga thesis abstract](https://dialnet.unirioja.es/servlet/tesis?codigo=217381&info=resumen) on two families and the [conference programme](https://web.archive.org/web/20030704000000id_/http://www.win.tue.nl/icalp2003/Schedule.html). In [Lengrand 2006, §9.4, pp. 261–262](https://theses.hal.science/tel-00134646/file/FrenchEnglish.pdf#page=287), the discussion of [GR03a] assumes strongly normalizing types and mentions typing normal proof terms without cuts. Figure 9.7 poses Lengrand's own related question. Neither his account nor the abstract fixes all the hypotheses of the ICALP theorem. Failure of CE alone gives no failure of EP by the advertised implication. Using its contrapositive here would require checking the specification hypotheses and the precise EP conclusion.
    - **Verdict.** No prior resolution follows from either the inspected pages or the two ENTCS examples. ICALP pp. 958–968 remain necessary to check Fig. 1, normalization, the exact quantifiers in CE and EP, and the translation of the product premise and final expansion. See also Adams 2006 p. 240, Siles 2010 p. 36 and Lengrand–Dyckhoff–McKinna 2011 p. 4.

11. **Robin Adams (2006; online 28 October 2005)**, *Pure type systems with judgemental equality*, Journal of Functional Programming 16(2), pp. 219–246; and **TLCA List of Open Problems, Problem #23** (sheet updated 4 February 2014).
    - **Stable links:** [doi:10.1017/S0956796805005770](https://doi.org/10.1017/S0956796805005770) ([Cambridge PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/43C76AF58785F4F6EC41F4D94FFE74C6/S0956796805005770a.pdf/div-class-title-pure-type-systems-with-judgemental-equality-div.pdf), SHA-256 `755d307065b9f3a99d394bbe280f35863e793b00d3290407442d5acdc45af6a8`); [TLCA 23 web page](https://tlca.di.unito.it/opltlca/opltlcasu30.html); [TLCA 23 PDF](https://tlca.di.unito.it/opltlca/problem23.pdf) (SHA-256 `4bdb5a073d77f511460c404a2efae21e61cebdc2ea1a2ce2d2ad07cd19ad383f`).
    - **Scope.** Theorems 4.5–4.6 pp. 237–238 concern equivalence with judgmental equality for functional PTSs. Pages 239–240 discuss EP as unfinished. On the [individual sheet](https://tlca.di.unito.it/opltlca/problem23.pdf) and in the [anthology p. 18](https://tlca.di.unito.it/opltlca/opltlca.pdf#page=18), the printed expansion from $m:B$ to $m:A$ sorts **old** $B$ and requires $B\twoheadrightarrow A$. This step is already available by unchecked reduction. The prose about injectivity needs Barthe's rule qualification. The sheet dates his article to 1998, while the journal issue is November 1999.
    - **Verdict.** Report the printed test and Pollack's historical question separately. Their difference is visible before using the new witness. See [the direction check](../sources/README.md#which-way-does-the-arrow-go).

12. **Vincent Siles (25 November 2010)**, *Investigation on the typing of equality in type systems*, PhD thesis, École Polytechnique; and **Vincent Siles and Hugo Herbelin (March 2012)**, *Pure Type System conversion is always typable*, Journal of Functional Programming 22(2), pp. 153–180.
    - **Stable links:** [Siles thesis PDF](https://www.lix.polytechnique.fr/~vsiles/papers/thesis.pdf) (SHA-256 `1a99aea53073794cf60e4c1a53e53f060b36a198ef62aaabc3b6d4f1cdd229da`); [doi:10.1017/S0956796812000044](https://doi.org/10.1017/S0956796812000044) ([Cambridge PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/0BFD4C10E4EBB7884E906982CD1B017F/S0956796812000044a.pdf/div-class-title-pure-type-system-conversion-is-always-typable-div.pdf), SHA-256 `36e7f74168e133133071311f31d1873e6dca17410f81efed57abf4e1dee69f35`).
    - **Checked locations:** Siles (2010), §2.2 (printed pp. 36–37, PDF pp. 44–45), §2.3–2.4 (printed pp. 45–54, PDF pp. 53–62), especially Figure 2.7 and Theorem 2.4.2 (printed p. 53, PDF p. 61). Siles & Herbelin (2012), checked in full (28 pp., pp. 153–180).
    - **Delayed product.** Siles p. 37 leaves the general question open. Theorem 2.4.1 starts from the sequent calculus. Theorem 2.4.2 starts from ordinary natural deduction and yields a reduct of the type. Figure 2.7 permits a sorted $B'$ with $B'\twoheadrightarrow B$ when the body was assigned $B$. The delayed rule sorts $B'$ in $d_{\mathrm{ep}}$. Historical abstraction needs an $R$ proof of $B:s_2$ in the body context. A reduction lemma in the delayed system alone does not translate that premise into $R$. See pp. 50–51 and 54.
    - **Proof source.** In the [author's Coq archive](https://www.lix.polytechnique.fr/~vsiles/coq/sequents2/sequents_delay.tar.bz2), see `sequents2/dn_typ_alt.v` lines 28–32 (`cLa`), 354–355 (`SR_exp`), 433–468 (`postpone`). The separate sequent argument is in `sc_glue.v` around line 165. This was a source inspection, without a Coq build.
    - **Verdict.** The 2010 output rule is weaker. Theorem 4.5 in the 2012 paper equates ordinary typing with a presentation using typed equality. Equality still allows both directions. It gives no reduction-only derivation.

13. **Stéphane Lengrand, Roy Dyckhoff, and James McKinna (22 March 2011 according to the article)**, *A Focused Sequent Calculus Framework for Proof-Search in Pure Type Systems*, Logical Methods in Computer Science 7(1:6), pp. 1–35.
    - **Stable link:** [doi:10.2168/LMCS-7(1:6)2011](https://doi.org/10.2168/LMCS-7%281%3A6%292011) ([LMCS PDF](https://lmcs.episciences.org/842/pdf), SHA-256 `90bd9dc6e02ff14207231d8287e400d5ad2a00bf405cb1020c2ecacb7f66dbb1`).
    - **Checked locations:** p. 4 and Theorem 5.2, p. 18. The PDF front page gives 22 March. Crossref lists 23 March. Both give 2011.
    - **Scope.** Theorem 5.2 treats proof search for a quasi-normal target with a separate type-sorting judgment. The proof-search calculus `PS` does not check the type premises internally. Soundness needs the stated typing proviso. Recovering full derivations can reintroduce expansions and cuts.
    - **Verdict.** The paragraph after Theorem 5.2 explicitly separates this result from EP. Earlier, [Lengrand's thesis](https://theses.hal.science/tel-00134646/file/FrenchEnglish.pdf) (2006), pp. 261–262, Figure 9.7, pinpoints the missing product proof after taking a common reduct and discusses the possibility of a counterexample. That discussion provides no closed witness.

14. **François Thiré (2019–2020)**, *Cumulative Types Systems and Levels* (LFMTP 2019) and *Interoperability between proof systems using the logical framework Dedukti* (PhD thesis, Université Paris-Saclay, 2020).
    - **Stable links:** [LFMTP 2019 abstract](https://github.com/LFMTP/lfmtp-page/blob/d4ad274bb94ed6191fc75b554d2e775a246e97b9/workshops/2019/inc/abstracts/thire.txt); [doi:10.70675/a0401fc4z9e58z488ez84bezd17c69085acb](https://doi.org/10.70675/a0401fc4z9e58z488ez84bezd17c69085acb). [2019 text](https://inria.hal.science/hal-02150179v1/document) (SHA-256 `a5bff45f91d13e36149064cc4e90e382194e0a772b7c4261705f797793f64bc3`) and [3 December 2020 thesis](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/thire-phd20.pdf#page=82) (SHA-256 `4975ecd7d53f5f1879cbf0fb9ae9f910d40c6849dff956047a0ae7ea1f8ec619`).
    - **2019.** Definitions 2.1–2.2 and 3.1 and Theorem 3.2 pp. 4–5. Strong subject reduction here means that one can choose a derivation, possibly at another level, stable at **every subtree**. All subject reducts must keep the assigned type at that subtree's level. This implies EP. Theorem 4.1 assumes a valid order on derivations to obtain such levels. Ordinary subject reduction alone does not preserve a level.
    - **2020.** Definition 1.3.3 takes PTSs as cumulative type systems with empty cumulativity. Definition 3.1.2 pp. 78–79 requires levels closed under subtrees, preserved by the chosen subject-reduction operation, and lower for the chosen type derivation at a successor level. Figures 3.1–3.2 pp. 80–81 keep the product check. Type reduction generally checks the destination, with a separate rule for a sort. Compare Conjecture 7, Definition 3.2.2 and Theorem 3.2.4 p. 83. The theorem gives the same context and subject at a reduct of the requested type **for well-structured derivations**. Universality is Conjecture 9 p. 91. See also §3.5 p. 99.
    - **Verdict.** This is a genuinely relevant sufficient condition. With empty cumulativity, Figure 3.1 gives only β-reduction. The sort case is reflexive and the product case follows by compatibility in both components. Induct on Figure 3.2, carrying a valid $R$ context for lookup and weakening, forgetting the extra target check and retaining the product proof. This sends its output to $R$ in one direction. No result inspected supplies the required levels uniformly. We use this comparison only to test priority and make no separate formal claim about Conjecture 9.

15. **OpenTCS problem entry** (*Expansion Postponement for Pure Type Systems*).
    - **Stable link:** [opentcs.cc/problems/expansion-postponement-for-pure-type-systems/](https://opentcs.cc/problems/expansion-postponement-for-pure-type-systems/) (checked 16 December 2026).
    - **Exact content:** Marked "Unverified" and explicitly states that its status follows the 21 July 2014 snapshot of Adams's TLCA page without independent updates since then.
    - **Verdict:** **Secondary tracker only; adds no post-2014 evidence.**

### 3. Recent 2025–2026 preprints and formalizations

16. **`jiamo/lambda-computability` (30 October 2026, Lean 4)**, commit `5474f4f3ff36b73d22cd96af8db49734374cc88d` (confirmed still default-branch HEAD on 16 December 2026).
    - **Stable link:** [M29-EP-NOTE.md](https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/docs/goal/evidence/M29-EP-NOTE.md); [Start/PTSExpansion.lean](https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/Start/PTSExpansion.lean); [Start/PTSExpansionLevels.lean](https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/Start/PTSExpansionLevels.lean); [docs/goal/evidence/M29-EP.md](https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/docs/goal/evidence/M29-EP.md).
    - **Exact match on the question.** [`PTSExpansion.lean` lines 30–51](https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/Start/PTSExpansion.lean#L30-L51) uses the same product proof and unchecked one-step reduction, iterated by the derivation. [Lines 291–354](https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/Start/PTSExpansion.lean#L291-L354) relate EP to preserving a sort under subject reduction in $R$. Song 1997, Theorem 2.4, already gives this equivalence in mathematical form. One-step preservation iterates to Definition 2.1. The Lean source does not unconditionally establish preservation. The seed and six contractions show directly why preservation at every step is impossible here.
    - **Positive scope.** [`PTSExpansionLevels.lean` lines 34–41](https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/Start/PTSExpansionLevels.lean#L34-L41) takes bounded natural levels. Axioms raise level by one. A product's result has the codomain level, which cannot exceed the domain level. Line 284 proves EP without functionality or normalization. Completeness for the further syntax-directed system also requires functionality (`M29-EP-NOTE.md`, Theorem 2). Examples include $\lambda U^-$ and a [non-functional five-sort $W$](https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/Start/PTSExpansionBeyondPoll.lean#L12-L19) with a non-normalizing type. The repository also has other positive cases, e.g. [CoC](https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/Start/PTSExpansionSNGeneric.lean#L594).
    - **Verdict.** The self-axiom would require $\ell(\star)=\ell(\star)+1$. See [`lambdaStar_not_stratified`](https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/Start/PTSExpansionLevels.lean#L362). The repository also discusses the premise missing from Poll's substitution sketch and a bounded Hurkens test, detailed below. Compare the [October history](https://github.com/jiamo/lambda-computability/commits/5474f4f3ff36b73d22cd96af8db49734374cc88d/Start/PTSExpansionLevels.lean). These are source and history checks, without replaying the external Lean project.

17. **OpenAI (25 September 2026)**, *Weak and strong normalization in pure type systems*, and **Francisco R. Villatoro (December 2026)**, *Strong normalization for the K-extension of arbitrary pure type systems* (2 December 2026) and *Variable-headed continuations in cut-free sequent calculi for pure type systems* (1 December 2026).
    - **Stable links:** [OpenAI preprint](https://github.com/openai/math/tree/main/preprints/Weak-and-strong-normalization-in-pure-type-systems-September-25-2026); [Villatoro K-extension (`2612.00215v1`)](https://hexagonmath.org/pdf/2612.00215v1) (recovered 16 December after an earlier HTTP 500, matching 13 December, SHA-256 `2cffecf8043a2ac64de72114584c3a7d0c0f4612c13aa7bf27eb30e877550404`, and Lean artifact [doi:10.5281/zenodo.24658978](https://doi.org/10.5281/zenodo.24658978)); [Villatoro continuations (`2612.00120v1`)](https://hexagonmath.org/pdf/2612.00120v1) (SHA-256 `d73ba4bac0e17d38210b0badba5f39ca885436a9cfc2741bc9e6cc11ba6907df`; Lean artifact [doi:10.5281/zenodo.24662300](https://doi.org/10.5281/zenodo.24662300)).
    - **Normalization.** [OpenAI Theorem 1](https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Weak-and-strong-normalization-in-pure-type-systems-September-25-2026/paper.pdf) assumes weak normalization of all legal expressions in all valid contexts, including annotations. It concludes strong normalization for the ordinary system. Villatoro, Theorems 1.1 and 5.3, obtains strong normalization for the K-extension and the intrinsic marked extension under system-wide weak normalization. [C017](../research/claims/C017.md) checks the implication **from** the marked hypothesis to EP. It does not incorporate the external theorem.
    - **Continuations.** Villatoro, [Theorem 1](https://hexagonmath.org/pdf/2612.00120v1#page=2) and Corollary 7, preserves each fixed context, subject and type when restricting an **already cut-free** derivation. The later algorithmic application assumes weak cut elimination and normalization conditions, together with an effectively given finite specification. The equivalence alone supplies no passage from ordinary typing to cut-free typing.
    - **Verdict.** Neither argument supplies unrestricted EP or a prior counterexample. Both Villatoro PDFs were checked, without replaying external Lean artifacts.

18. **Pavel Sokolov and Alexander Kuklev (18 October 2026)**, *A sound pure type system with ranks as sorts and Type-in-Type*, [arXiv:2610.25085](https://arxiv.org/abs/2610.25085); and **Mario Carneiro, Thierry Coquand, Adrien Frabetti Mathieu, Meven Lennon-Bertrand, Paul-André Melliès and Stephanie Weirich (v2, 10 December 2026)**, *Definitional Inversion, without Normalisation*, [arXiv:2607.13662v2](https://arxiv.org/abs/2607.13662v2).
    - **Scope.** Sokolov and Kuklev's Theorem 5 concerns a ranked system with a domain-sorting abstraction rule. Though rank zero is self-typed, the product rank is $\max(r+1,s)$, so the all-zero triple is absent. See [the rank comparison](../sources/README.md#product-ranks-and-normal-types). Carneiro and coauthors' Theorem 2.32 is a semantic adequacy result supporting inversion of definitional equality in a theory including type-in-type and η. It does not extract reduction-only derivations.
    - **Further checks.** Thiago Felicissimo and Théo Winterhalter, [*Confluence Techniques for Dependent Type Theory with Typed Conversion*](https://inria.hal.science/hal-05520710/document) (2026), Theorems 3.2 and 3.7, treat typed parallel reduction and inversion. Remark 4.1 p. 293:14 invokes Howe loops to show why comparing erased terms too early can fail. This addresses equality after erasure, not loss of all $R$ assignments.
    - **Formal metatheory.** Sebastián Urciuoli's [2025 paper](https://arxiv.org/pdf/2510.12300), Theorems 4.9 and 4.11, compares PTS presentations with ordinary conversion. In his [2026 paper](https://arxiv.org/pdf/2607.20188), Theorem 2 is ordinary subject reduction and the impredicative consistency argument of Theorem 3 depends on normalization. Neither removes expansions in the traditional system.
    - **Verdict.** These are different judgments or hypotheses. In particular, even perfect inversion of convertible products does not sort the reduced product in $R$.

### 4. Earlier examples in the one-sort system $\lambda\star$ ($\star:\star$, $(\star,\star,\star)$)

To test priority for the stronger statement we checked examples in $\lambda\star$ itself and examples transported from $\lambda U^-$ or $\lambda U$ by collapsing sorts. This preserves positive typing derivations. It does not automatically preserve an impossibility result, since new typings can appear after the collapse.

- **The original proposal and the correction.** Girard's paradox (1972) and its one-sort consequences concern inconsistency. Meyer and Reinhold ([POPL 1986, pp. 287–295](https://doi.org/10.1145/512644.512671)) proposed transforming the paradox into a fixed point. Cite that as a proposal. In [*Typechecking is Undecidable When ‘Type’ is a Type*](https://hdl.handle.net/1721.1/149683) (MIT/LCS/TR-458, December 1989), Reinhold identifies two flaws, calls the fixed-point claim premature and leaves existence open in §§5.1–5.2 pp. 39–41. Theorem 3.9 p. 26 gives a looping combinator, used in the undecidability argument of §4. See also §2.3 p. 11 and Appendix A.1 p. 43. The presentation allows a body-only abstraction rule and conversion in typing. It gives no exclusion for traditional $R$.
- **Howe and subsequent looping results.** [Howe, Cornell TR 87-820](https://hdl.handle.net/1813/6660) (March 1987), pp. 3 and 11, §4, analyzes the construction in the Nuprl setting. Compare the historical discussion in Barthe and Coquand §3.1. Coquand and Herbelin, [*A-translation and looping combinators in pure type systems*](https://doi.org/10.1017/S0956796800000952) (January 1994), Theorem 2 and its application pp. 86–87, obtain looping combinators for inconsistent non-dependent logical PTSs and transport an instance to Type:Type. Theorem 3 concerns undecidability. The loop equations relate successive terms by β-conversion. They impose no constraint on the last rule in a typing proof.
- **Antonius J. C. Hurkens (1995)**, *A Simplification of Girard's Paradox*, TLCA 1995, LNCS 902, pp. 266–278, [doi:10.1007/BFb0014058](https://doi.org/10.1007/BFb0014058) ([scan PDF](https://www.cs.cmu.edu/~kw/scans/hurkens95tlca.pdf), SHA-256 `0d2ec4b81578f6533ff9a14fd26ab0cf8dc3500ad25f59ea3adca08676ccc0c2`). Supplies the compact paradoxical universe $U,\tau,\sigma,\Delta,\Omega$ in $\lambda U^-$ (p. 269) that underlies the paired-return construction. The contradiction uses ordinary typing. No reduction-only impossibility follows just from inconsistency.
- **Gilles Barthe and Thierry Coquand (2006; online 16 September 2003)**, *Remarks on the equational theory of non-normalizing pure type systems*, JFP 16(2), pp. 137–155, [doi:10.1017/S0956796803004726](https://doi.org/10.1017/S0956796803004726) ([Cambridge PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7802BAE4C650D853790158D63E0CC4FE/S0956796803004726a.pdf/div-class-title-remarks-on-the-equational-theory-of-non-normalizing-pure-type-systems-div.pdf), SHA-256 `fe7f7dfb31d81efd526fd5e6f18ea203500db0047494e6164c354994d248835d`). Definitions 11 and 14, Theorem 15, Figure 3 and Proposition 16 pp. 145–148 distinguish the indexed **annotated** loop from its domain-free erasure. The $\lambda\star$ specialization of annotated $Y_H$ is a looping combinator. Its erasure is a fixed-point combinator, a property the annotated term lacks. Theorem 17 concerns preservation of equational theory under erasure. This is a structural precursor of [C018](../research/claims/C018.md) and of paired return. It does not test traditional $R$ derivability.
- **Herman Geuvers and Joep Verkoelen (13 February 2015; TYPES 2025)**, *The non-typability of some fixed-point combinators in Pure Type Systems*, [YCOMB.pdf](https://www.cs.ru.nl/~herman/PUBS/YCOMB.pdf) (SHA-256 `10f17a1bea1db999e3578064e0ddab984f911a8b1569add4f60c56f26ad0185b`) and [TYPES 2025 abstract](https://msp-strath.github.io/MSPweb/types2025/abstracts/TYPES2025_paper58.pdf). Analyzes growing annotations in Hurkens-style indexed loops vs. true fixed-point combinators in $\lambda U$ (Definition 2.1, Corollary 3.3, §4, pp. 2, 12–13). See the [12 June 2025 slides](https://msp.cis.strath.ac.uk/types2025/slides/TYPES2025-slides58.pdf) 16–18. They exclude specified terms in $\lambda U$ and list the corresponding $\lambda\star$ tests as questions. They do not require an ordinary typing whose reducts lose all $R$ types.
- **Controls.** [C018](../research/claims/C018.md) has a direct $R$ typing of the closed identity despite an infinite sequence of possible returns. In [`M29-EP.md` lines 1916–1925](https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/docs/goal/evidence/M29-EP.md#L1916-L1925), a direct test types the collapsed Hurkens term in both systems. A derived candidate missed by bounded search also has an $R$ type at a one-step reduct of the requested assignment. Neither is a negative instance.
- **What the audit adds.** Pairing programs $C,H$ with declared variables $d:C^\top,l:H^\top$ forces a smaller product-sorting proof whatever reduct and assignment one chooses. The [strict descent](../experiments/paired-return-independent/negative.md#strict-descent) rules out finite derivations. Mere repetition, inconsistency, non-normalization or lack of an exact fixed point would not do this.

---

## Search log and coverage limits

### Original survey

The table records the [original survey](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/blob/3166447bbe873225a4952e55d773c448a53fa4cc/notes/paired-return-prior-work.md#search-log-and-coverage-limits) of 16 December 2026. The counts describe that search, including its truncations. The independent extension below also uses Consensus.

| Channel | Queries / scope | Results summary |
| --- | --- | --- |
| **Web search** | `"expansion postponement" "pure type systems" counterexample OR refuted OR fails OR false`; `"expansion postponement" "pure type systems" "Type : Type" OR "lambda-star" OR "non-normalizing" OR "non-normalising"`; `"Song Fangmin" "The expansion postponement in Pure Type Systems" JCST 1997`; `"Expansion Postponement" "Ruiz" OR "Gutierrez" OR "Siles" OR "Barthe" OR "Pollack" "Pure Type Systems"`; `"Expansion Postponement" "Siles" "Herbelin" OR "LMCS" OR "2012" OR "pure type systems"`; `"Expansion Postponement" "TLCA" "Problem 23" OR "opltlca" OR "opentcs" 2024 OR 2025 OR 2026`; `"Expansion Postponement" "pure type systems" site:arxiv.org OR site:hal.science OR site:github.com`; `"weak subject reduction" "pure type systems" "counterexample" OR "fails" OR "Pollack" OR "Poll"`; `"Expansion Postponement" "Pure Type Systems" ("thesis" OR "dissertation" OR "PhD")` | Returned classical literature (Pollack 1992/1994, Poll 1998, Barthe 1999, Gutiérrez–Ruiz 2003, Siles 2010, Adams TLCA 23), no counterexample to unrestricted traditional-rule EP. |
| **OpenAlex API** | Keyword search `"expansion postponement"` (76 works returned); forward-citation traces for Poll 1998 (14 citing works), Barthe 1999 (17 citing works), Song 1997 (2 citing works: Siles 2010, Thiré 2020), Gutiérrez–Ruiz ICALP 2003 (4 citing works), van Benthem Jutting–McKinna–Pollack 1994 (49 citing works, top 20 inspected), BHS 2001 (3 citing works), Adams 2006 (48 citing works, top 20 inspected), Siles–Herbelin 2012 (43 citing works, top 20 inspected). | Follow-ups included Lengrand–Dyckhoff–McKinna 2011, Thiré 2019/2020, Sokolov–Kuklev 2026, Carneiro et al. 2026. No resolution found in the items inspected. |
| **arXiv API** | `all:"expansion postponement"` | 0 matches; also checked `arXiv:2607.13662v2` directly. |
| **Crossref API** | Verified DOI metadata for 18 primary publications (Barendregt 1991, Geuvers–Nederhof 1991, van Benthem Jutting 1993, vBJ–McKinna–Pollack 1994, Hurkens 1995, Song 1997, Poll 1998, Severi 1998, Barthe 1999, BHS 2001, Gutiérrez–Ruiz 2002/2003 × 4, Adams 2006, Barthe–Coquand 2006, Lengrand–Dyckhoff–McKinna 2011, Siles–Herbelin 2012, Meyer–Reinhold 1986). | Confirmed exact years, volumes, issues, page ranges, and DOIs (correcting TLCA 23's 1998 date for Barthe 1999). |
| **GitHub code & repo search** | `gh search code "expansion postponement"`; `gh search repos "expansion postponement"`; `gh search code "ExpansionPostponement"`; checked `jiamo/lambda-computability` commit history via GitHub API. | The PTS-specific hits inspected in this search were this repository and `jiamo/lambda-computability` (unchanged since 30 Oct 2026, `5474f4f`). (Unrelated hit `zmli6/NewSP` uses "expansion postponement" for search-process operations.) |
| **Primary PDF / PS inspection** | Directly downloaded to a temporary directory outside the repo and inspected `proc92.ps.gz` (Pollack 1992), `lego1994.pdf` (Pollack 1994), `poll1998.pdf` & `poll1998_jfp.pdf` (Poll 1998), `barthe1999.pdf` (Barthe 1999), `tlca23.pdf` (Adams 2014), `adams2006.pdf` (Adams 2006), `siles2010.pdf` (Siles 2010), `lengrand2011_real.pdf` (LMCS 2011), `siles_herbelin2012.pdf` (JFP 2012), `hurkens1995.pdf`, `barthe_coquand2006.pdf`, `ycomb2015.pdf`, `villatoro_cont.pdf`, plus `LFMTP/lfmtp-page` Thiré 2019 abstract and `jiamo` `M29-EP-NOTE.md`. | Verified exact theorem numbers, rule displays, and quotations. |

### Independent extension on 16 December 2026

**Consensus discovery.** Seven ranked searches returned ten records each, before deduplication. These are the query strings in order.

    "expansion postponement" pure type systems Pollack counterexample papers:10
    Pure type systems sequent calculus cut elimination subject reduction delayed typing expansion postponement Gutiérrez Ruiz papers:10
    Pure type systems "expansion postponement" conjecture counterexample reduction-only typing conversion normalising types papers:10
    non-normalizing pure type systems type in type looping combinator λ* failure expansion postponement counterexample typed fixed-point combinators papers:10
    "weak subject reduction" expansion-free pure type systems "correctness of types" Poll counterexample reduction without expansion no reduct papers:10
    β expansion postponement "cut elimination" pure type systems well-structured derivation trees proof Thiré non-normalizing after 2014 papers:10
    "The computational behaviour of Girard's paradox" "type is not a type" type checking looping combinator Howe Meyer Reinhold Hurkens 1987 1986 impossible type Type:Type papers:10

I fetched the selected records before using them (47 fetches). Numbers below refer to the **individual** result lists. The links lead to indexed records. The article and theorem references above control the mathematical comparisons.

- First query, Song [[1]](https://consensus.app/papers/song-the-expansion-postponement-in-pure-type-systems/w:6a807ee4-14dc-483f-807a-60b369bee687/), Poll [[2]](https://consensus.app/papers/poll-expansion-postponement-for-normalising-pure-type/w:1de5844d-bdca-4c99-977b-da70d637feec/), Ruiz [[3]](https://consensus.app/papers/jim%C3%A9nez-expansion-postponement-problem-for-pure-type/w:2acc5069-c1aa-43a4-8f7f-d65e1765cadf/), Barthe–Hatcliff–Sørensen [[4]](https://consensus.app/papers/barthe-hatcliff-an-induction-principle-for-pure-type-systems/w:31fc6493-135c-4cd3-9da0-401e35ada5a3/), Barthe [[5]](https://consensus.app/papers/barthe-typechecking-injective-pure-type-systems/w:622bb675-c5d3-4a31-a2f4-f7a967252852/), Gutiérrez–Ruiz ICALP [[6]](https://consensus.app/papers/guti%C3%A9rrez-ruiz-expansion-postponement-via-cut-elimination-in/w:5b6e2812-d07f-496c-adb5-3ecc969781be/) and Pollack [[7]](https://consensus.app/papers/pollack-poll-typechecking-in-pure-type-systems/w:1e36903e-bded-4528-9e1a-cdac8faedeac/). Second query, Villatoro [[2]](https://consensus.app/papers/villatoro-variableheaded-continuations-in-cutfree-sequent/w:afdd1308-8472-4de2-80ed-c19ef9df76fe/) and LOPSTR [[7]](https://consensus.app/papers/guti%C3%A9rrez-ruiz-a-cutfree-sequent-calculus-for-pure-type-systems/w:42583885-27df-418d-a534-fb7c5d7797d9/). The fifth found Adams [[6]](https://consensus.app/papers/adams-pure-type-systems-with-judgemental-equality/w:5f63ce37-93f3-43dc-83be-37cc98297a54/).
- **References and citing papers.** I traced a combined set of those first seven seeds, Villatoro, LOPSTR and ENTCS 84 (DOI). Ten-record pages gave 44 forward and 60 backward records, each followed by an empty page. The forward results included Thiré's thesis [[1]](https://consensus.app/papers/thir%C3%A9-interoperability-between-proof-systems-using-the/w:f6c84fa6-1a29-4e65-a323-9776eb5f5d30/), Lengrand–Dyckhoff–McKinna [[2]](https://consensus.app/papers/lengrand-dyckhoff-a-focused-sequent-calculus-framework-for-proof/w:418f9f81-1889-4ae5-a552-1650cf2ea738/), Siles [[3]](https://consensus.app/papers/siles-investigation-on-the-typing-of-equality-in-type/w:bc4eb4be-030e-45ab-80f6-56746cd43e8c/) and Lengrand's thesis [[6]](https://consensus.app/papers/lengrand-normalisation-et-%C3%A9quivalence-en-th%C3%A9orie-de-la/w:3f14d42d-d3bc-4016-9f7c-8935fe26dccf/). The backward results included the 1999 Málaga thesis [[11]](https://consensus.app/papers/jim%C3%A9nez-sistemas-de-tipos-puros-con-universos/w:ce09279e-83eb-49a0-8ca7-fe3ad850f52e/), Poll's 1993 checker [[23]](https://consensus.app/papers/poll-a-typechecker-for-bijective-pure-type-systems/w:9fef475d-dda6-45b2-80de-e026ff85c3b2/), Severi [[53]](https://consensus.app/papers/severi-type-inference-for-pure-type-systems/w:7ca5c083-9924-4488-8241-c82f6ea19bf1/) and the semi-full closure paper [[58]](https://consensus.app/papers/barthe-the-semifull-closure-of-pure-type-systems/w:cca513d1-c851-4d6f-b6a0-ef4293d6f58b/). The sixth query located Thiré's 2019 text [[7]](https://consensus.app/papers/thir%C3%A9-cumulative-types-systems-and-levels/w:653538a4-9e50-41b9-8a47-67b8b422db60/).
- I sampled 20 records each way for the two later theses by Thiré and Siles, Pollack's thesis, Ruiz's thesis and WFLP article, checking algorithms, bijective systems, order functionality and typed conversion. I inspected the first 20 recent citations from 2021 onward for an expanded set, then 20 each way including Adams, Pollack and the extension literature. This last set included the 2001 Spanish paper [[3]](https://consensus.app/papers/barthe-jim%C3%A9nez-tipos-principales-y-cierre-semicompleto-para/w:0af6c34e-2724-4110-99aa-ee49bcc4df09/) and a forward link from Adams to typed conversion [[9]](https://consensus.app/papers/siles-herbelin-pure-type-system-conversion-is-always-typable/w:46a93acb-bc4b-4a40-9535-d5cf874b5310/). These samples are truncated. Some records are duplicates or versions of the same work.
- **Looping test.** The fourth query found Barthe–Coquand [[3]](https://consensus.app/papers/barthe-coquand-remarks-on-the-equational-theory-of-nonnormalizing/w:2d5073d3-2dc8-49d6-b60a-480f32d0e452/) and Coquand–Herbelin [[4]](https://consensus.app/papers/coquand-herbelin-atranslation-and-looping-combinators-in-pure-type/w:d0f2719b-acfa-4811-acdd-09124070ecab/). The seventh led to Howe [[1]](https://consensus.app/papers/howe-the-computational-behaviour-of-girards-paradox/w:bbd46e5e-47c2-424e-9a00-f5babdd39d71/), Hurkens [[2]](https://consensus.app/papers/hurkens-a-simplification-of-girards-paradox/w:fd8df262-8530-42b9-a8a8-c7dc32b31c9d/), Meyer–Reinhold [[3]](https://consensus.app/papers/meyer-reinhold-type-is-not-a-type/w:01f2cfc5-589b-4a69-8e60-e38e93c2ccb9/) and Reinhold's correction [[4]](https://consensus.app/papers/reinhold-typechecking-is-undecidable-when-type-is-a-type/w:fcd91aec-6b82-4f1b-aebc-c437a531afb4/).
- Consensus full-text requests did not supply Song, ICALP, either Ruiz WFLP record, the 2001 workshop paper, the 1994 checking paper or BHS. I used publisher pages, institutional archives, original source displays and accessible article text separately. In particular I recovered the BHS text, Severi's author copy, both Thiré texts and both December Villatoro preprints. Archived proceedings then supplied the WFLP 2000 and Évora 2001 full texts. The 2000 Cuba programme linked the abstract. A later check of the JCST journal itself supplied Song in full.

**Forward checks outside Consensus.** [OpenAlex title search](https://api.openalex.org/works?filter=title.search:expansion%20postponement&per_page=10&select=id,title,publication_year,doi,open_access,cited_by_count) for `expansion postponement` gave 17 records, including unrelated uses. [Text search](https://api.openalex.org/works?search=%22expansion%20postponement%22%20%22pure%20type%20systems%22&per_page=10&select=id,title,publication_year,doi,open_access,cited_by_count) for `"expansion postponement" "pure type systems"` gave 18. [Combined citations to Song and ICALP](https://api.openalex.org/works?filter=cites:W2023074424%7CW1879598885&per_page=10&select=id,title,publication_year,doi,open_access,referenced_works) returned six records. The Song links were Siles and Thiré. The ICALP links were Adams, ENTCS 84, Lengrand's thesis and Lengrand–Dyckhoff–McKinna. The [expanded six-record seed set](https://api.openalex.org/works?filter=cites:W2118612811%7CW4453196%7CW1982157045%7CW2058956541%7CW2023074424%7CW1879598885&per_page=10&select=id,title,publication_year,doi,open_access,referenced_works&sort=publication_year:desc) gave 22 citing records and the [Thiré and Siles set](https://api.openalex.org/works?filter=cites:W2948578839%7CW7149678300%7CW204594666&per_page=10&select=id,title,publication_year,doi,open_access,referenced_works&sort=publication_year:desc) gave 43. These lists were followed through their last pages in batches of ten. Ordering and counts may change. Citation graphs miss non-indexed versions.

**Other routes.** I followed the original TLCA display and references, the bibliographies and citing passages above, author lists, arXiv, HAL, DBLP, Dialnet, proceedings and institutional copies. Additional terms included `"semi-full closure"`, `"functional kernel"`, `"Tipos principales y cierre"`, `"Sistemas de Tipos Puros Extendidos"` and Song's title and DOI. On [Hexagon](https://hexagonmath.org/search?q=pure+type+systems), `pure type systems` returned the two Villatoro records, and [`expansion postponement`](https://hexagonmath.org/search?q=expansion+postponement) gave no matching item. GitHub code checks included `ExpansionPostponement`, `SortedSubjectReductionR` and `"expansion postponement"` (first ten per query), and repository searches included `"pure type systems"` (first twenty). I inspected the pinned Lean sources and Siles's Coq release. No external proof library was rebuilt.

**Metadata.** I checked 18 DOI records against Crossref, covering the 15 DOI-bearing BibTeX entries plus ENTCS 76, LOPSTR and Barthe 1998. The LMCS article itself supplies its pagination. The MIT and Cornell records supply the report titles, authors and dates. The 23 file digests printed in this note match the inspected source copies. Availability of full text differs from availability of metadata.

### Follow-up on the two closest texts

- **Citation check.** A further joint Consensus citation search for Song and ICALP returned ten records and an empty next page. Two additional fetches were versions of Adams and Lengrand. Multiple records can represent a single work. A suggested citation from *Order Functional Pure Type Systems* to Song was not corroborated by the article's reference list. I do not use that edge.
- **Availability check.** The [JCST journal record](https://jcst.ict.ac.cn/article/id/469) supplied the complete article even though the indexes did not give me the text. For ICALP I checked the DOI, [Springer volume](https://link.springer.com/book/10.1007/3-540-45061-0), [Eindhoven proceedings record](https://research.tue.nl/en/publications/automata-languages-and-programming-30th-international-colloquium-/), [Málaga chapter record](https://portaldelainvestigacion.uma.es/documentos/6624661cdc30f904d769a93c), [Málaga thesis record](https://portaldelainvestigacion.uma.es/documentos/6393e033a88bbe44501dacbe), [archived author page](https://web.archive.org/web/20060222004145id_/http://www.lcc.uma.es:80/~pacog/), [Málaga research profile](https://bigdata.uma.es/francisco-gutierrez-lopez), [ResearchGate record](https://www.researchgate.net/publication/220897275_Expansion_Postponement_via_Cut_Elimination_in_Sequent_Calculi_for_Pure_Type_Systems), OpenAlex, Semantic Scholar, CORE, OpenAIRE and zbMATH. I also checked proceedings access via [Google Books](https://books.google.co.uk/books?id=Aq2oCAAAQBAJ&pg=PA958), [HathiTrust](https://catalog.hathitrust.org/Record/100826150) and the [Internet Archive](https://archive.org/details/automatalanguage0000inte_a5a3). The Málaga repository returned zero title matches for both [the chapter phrase](https://riuma.uma.es/rest/api/discover/search/objects?query=title%3A%22Expansion%20Postponement%20via%20Cut%20Elimination%22&size=5) and [the dissertation title](https://riuma.uma.es/rest/api/discover/search/objects?query=title%3A%22C%C3%A1lculo%20de%20secuentes%20para%20sistemas%20de%20tipos%20puros%22&size=5). Only the Springer preview supplied original chapter pages in these checks. Some catalog and archive requests failed or had limited access. These results leave open the possibility of a public copy.
- **Targeted searches.** I checked the chapter DOI and title, the distinctive phrase `"CE is an open problem for generic normalized systems"`, `"Sequent Calculi for Pure Type Systems" "06/02"`, the Spanish thesis title and `"posposición" "sistemas de tipos puros" "secuentes"`. The phrase also occurs in LOPSTR. The [Dialnet thesis record](https://dialnet.unirioja.es/servlet/tesis?codigo=217381) lists no full text. The author-site link for 06/02 in the ICALP reference list did not yield the report.

### Inaccessible or gated items

The following limits still apply after the follow-up. Where a source could only be identified indirectly, its hypotheses remain unverified.

- **van Benthem Jutting, McKinna, Pollack (1994)**, LNCS 806:19–61 — paywalled on Springer. Checked via Springer abstract, Crossref metadata, and detailed citations in Pollack (1994), Poll (1998), and Barthe (1999).
- **Meyer and Reinhold (1986).** The review of their fixed-point claim relies on Reinhold's 1989 account, Howe and later technical discussions. The original POPL full text was unavailable.
- **Ruiz Jiménez and collaborators.** I recovered and checked the WFLP 2000 and Évora 2001 texts. I did not recover the full 1999 thesis, the separate 2000 Cuba paper, Barthe's 1998 closure paper or the two additional items cited under ENTCS 76. The 2001 discussion specifies a normalization hypothesis for its unpublished source.
- **Gutiérrez and Ruiz (2003).** I could inspect ICALP pp. 956–957, the chapter references, the Málaga thesis abstract and subsequent citations. The remaining eleven pages and full thesis are gaps. LOPSTR and ENTCS are separate papers. I checked the rules and conclusion of the former and the positive and negative results of the latter. The May 2002 technical report also remains unchecked.
- **Additional presentation variants.** An abstract about type checking, principal types, a conservative extension, substitution or decidability is insufficient without an explicit reduction-only simulation. The next text to check is the full ICALP translation, especially its treatment of normal forms, codomain sorting and conversion.


- **Search boundaries.** This review cannot exclude unindexed work, unpublished or unsearched non-English material, private formalizations, or posts in mailing-list archives outside the search results. A status page is not evidence that no one has solved the problem.

---

## Verified bibliography entries

The entries below are for reuse. Metadata verification does not imply access to the proof. See the source-by-source checks and access limits above.

### BibTeX

```bibtex
@misc{adams2014tlca23,
  author       = {Robin Adams},
  title        = {Problem \#23: Expansion Postponement for Pure Type Systems},
  howpublished = {TLCA List of Open Problems},
  year         = {2014},
  month        = feb,
  note         = {Dated 1992; problem sheet updated 4 February 2014},
  url          = {https://tlca.di.unito.it/opltlca/problem23.pdf}
}

@article{adams2006judgemental,
  author  = {Robin Adams},
  title   = {Pure type systems with judgemental equality},
  journal = {Journal of Functional Programming},
  volume  = {16},
  number  = {2},
  pages   = {219--246},
  year    = {2006},
  doi     = {10.1017/S0956796805005770}
}

@incollection{barendregt1992lambda,
  author    = {Henk Barendregt},
  title     = {Lambda Calculi with Types},
  booktitle = {Handbook of Logic in Computer Science},
  editor    = {S. Abramsky and Dov M. Gabbay and T. S. E. Maibaum},
  volume    = {2},
  pages     = {117--309},
  publisher = {Oxford University Press},
  year      = {1992}
}

@article{barthe1999injective,
  author  = {Gilles Barthe},
  title   = {Type-checking injective pure type systems},
  journal = {Journal of Functional Programming},
  volume  = {9},
  number  = {6},
  pages   = {675--698},
  year    = {1999},
  doi     = {10.1017/S0956796899003573}
}

@article{barthe2006equational,
  author  = {Gilles Barthe and Thierry Coquand},
  title   = {Remarks on the equational theory of non-normalizing pure type systems},
  journal = {Journal of Functional Programming},
  volume  = {16},
  number  = {2},
  pages   = {137--155},
  year    = {2006},
  doi     = {10.1017/S0956796803004726}
}

@article{barthe2001induction,
  author  = {Gilles Barthe and John Hatcliff and Morten Heine B. S{\o}rensen},
  title   = {An induction principle for pure type systems},
  journal = {Theoretical Computer Science},
  volume  = {266},
  number  = {1--2},
  pages   = {773--818},
  year    = {2001},
  doi     = {10.1016/S0304-3975(00)00373-X}
}

@inproceedings{gutierrez2003icalp,
  author    = {Francisco Guti{\'e}rrez and Blas C. Ruiz},
  title     = {Expansion Postponement via Cut Elimination in Sequent Calculi for Pure Type Systems},
  booktitle = {Automata, Languages and Programming (ICALP 2003)},
  series    = {Lecture Notes in Computer Science},
  volume    = {2719},
  pages     = {956--968},
  publisher = {Springer},
  year      = {2003},
  doi       = {10.1007/3-540-45061-0_74}
}

@article{gutierrez2003entcs,
  author  = {Francisco Guti{\'e}rrez and Blas C. Ruiz},
  title   = {Cut Elimination in a Class of Sequent Calculi for Pure Type Systems},
  journal = {Electronic Notes in Theoretical Computer Science},
  volume  = {84},
  pages   = {105--116},
  year    = {2003},
  doi     = {10.1016/S1571-0661(04)80848-X}
}

@inproceedings{hurkens1995paradox,
  author    = {Antonius J. C. Hurkens},
  title     = {A Simplification of {G}irard's Paradox},
  booktitle = {Typed Lambda Calculi and Applications (TLCA 1995)},
  series    = {Lecture Notes in Computer Science},
  volume    = {902},
  pages     = {266--278},
  publisher = {Springer},
  year      = {1995},
  doi       = {10.1007/BFb0014058}
}

@misc{jiamo2026lambda,
  author       = {jiamo},
  title        = {Levels, expansion postponement and syntax-directed typing for stratified {PTS}s},
  howpublished = {Lean 4 repository \texttt{jiamo/lambda-computability}, commit \texttt{5474f4f}},
  year         = {2026},
  month        = oct,
  url          = {https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/docs/goal/evidence/M29-EP-NOTE.md}
}

@article{lengrand2011focused,
  author  = {St{\'e}phane Lengrand and Roy Dyckhoff and James McKinna},
  title   = {A Focused Sequent Calculus Framework for Proof-Search in Pure Type Systems},
  journal = {Logical Methods in Computer Science},
  volume  = {7},
  number  = {1:6},
  pages   = {1--35},
  year    = {2011},
  doi     = {10.2168/LMCS-7(1:6)2011}
}

@inproceedings{meyer1986type,
  author    = {Albert R. Meyer and Mark B. Reinhold},
  title     = {``{T}ype'' is Not a Type},
  booktitle = {Proceedings of the 13th ACM SIGACT-SIGPLAN Symposium on Principles of Programming Languages (POPL '86)},
  pages     = {287--295},
  publisher = {ACM},
  year      = {1986},
  doi       = {10.1145/512644.512671}
}

@article{poll1998expansion,
  author  = {Erik Poll},
  title   = {Expansion postponement for normalising pure type systems},
  journal = {Journal of Functional Programming},
  volume  = {8},
  number  = {1},
  pages   = {89--96},
  year    = {1998},
  doi     = {10.1017/S095679689700292X}
}

@inproceedings{pollack1992typechecking,
  author    = {Randy Pollack},
  title     = {Typechecking in Pure Type Systems},
  booktitle = {Informal Proceedings of the 1992 Workshop on Types for Proofs and Programs, B{\aa}stad, Sweden},
  pages     = {271--288},
  year      = {1992},
  url       = {https://www.lfcs.inf.ed.ac.uk/research/types-bra/proc/proc92.ps.gz}
}

@phdthesis{pollack1994lego,
  author = {Robert Pollack},
  title  = {The Theory of {LEGO}: A Proof Checker for the Extended Calculus of Constructions},
  school = {University of Edinburgh},
  year   = {1994},
  url    = {https://era.ed.ac.uk/bitstream/handle/1842/504/Pollack_pdf?isAllowed=y&sequence=2}
}

@phdthesis{siles2010thesis,
  author = {Vincent Siles},
  title  = {Investigation on the typing of equality in type systems},
  school = {{\'E}cole Polytechnique},
  year   = {2010},
  month  = nov,
  url    = {https://www.lix.polytechnique.fr/~vsiles/papers/thesis.pdf}
}

@article{siles2012conversion,
  author  = {Vincent Siles and Hugo Herbelin},
  title   = {Pure Type System conversion is always typable},
  journal = {Journal of Functional Programming},
  volume  = {22},
  number  = {2},
  pages   = {153--180},
  year    = {2012},
  doi     = {10.1017/S0956796812000044}
}

@article{song1997expansion,
  author  = {Fangmin Song},
  title   = {The expansion postponement in Pure Type Systems},
  journal = {Journal of Computer Science and Technology},
  volume  = {12},
  number  = {6},
  pages   = {555--563},
  year    = {1997},
  doi     = {10.1007/BF02947207}
}

@inproceedings{vbj1994checking,
  author    = {L. S. van Benthem Jutting and James McKinna and Robert Pollack},
  title     = {Checking Algorithms for Pure Type Systems},
  booktitle = {Types for Proofs and Programs (TYPES 1993)},
  series    = {Lecture Notes in Computer Science},
  volume    = {806},
  pages     = {19--61},
  publisher = {Springer},
  year      = {1994},
  doi       = {10.1007/3-540-58085-9_71}
}

@techreport{howe1987computational,
  author      = {Douglas J. Howe},
  title       = {The Computational Behaviour of {Girard}'s Paradox},
  institution = {Cornell University, Department of Computer Science},
  number      = {TR 87-820},
  year        = {1987},
  url         = {https://hdl.handle.net/1813/6660}
}

@techreport{reinhold1989typechecking,
  author      = {Mark B. Reinhold},
  title       = {Typechecking is Undecidable when `{Type}' is a Type},
  institution = {Massachusetts Institute of Technology, Laboratory for Computer Science},
  number      = {MIT/LCS/TR-458},
  year        = {1989},
  url         = {https://hdl.handle.net/1721.1/149683}
}

@article{coquand1994looping,
  author  = {Thierry Coquand and Hugo Herbelin},
  title   = {{A}-translation and looping combinators in pure type systems},
  journal = {Journal of Functional Programming},
  volume  = {4},
  number  = {1},
  pages   = {77--88},
  year    = {1994},
  doi     = {10.1017/S0956796800000952}
}

@article{severi1998inference,
  author  = {Paula Severi},
  title   = {Type Inference for Pure Type Systems},
  journal = {Information and Computation},
  volume  = {143},
  number  = {1},
  pages   = {1--23},
  year    = {1998},
  doi     = {10.1006/inco.1998.2708}
}

@phdthesis{thire2020interop,
  author = {Fran{\c c}ois Thir{\'e}},
  title  = {Interoperability between proof systems using the logical framework {Dedukti}},
  school = {Universit{\'e} Paris-Saclay},
  year   = {2020},
  note   = {NNT 2020UPASG053},
  url    = {https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/thire-phd20.pdf}
}

@inproceedings{ruiz2000universes,
  author    = {Blas C. {Ruiz Jim{\'e}nez}},
  title     = {Expansion Postponement Problem for Pure Type Systems with Universes},
  booktitle = {9th International Workshop on Functional and Logic Programming (WFLP 2000)},
  pages     = {210--224},
  year      = {2000},
  url       = {https://web.archive.org/web/20070216003722id_/http://www.dsic.upv.es:80/~wflp2000/paper26.ps.gz}
}

@inproceedings{barthe2001tipos,
  author    = {Gilles Barthe and Blas C. {Ruiz Jim{\'e}nez}},
  title     = {Tipos principales y cierre semi-completo para sistemas de tipos puros extendidos (trabajo en desarrollo)},
  booktitle = {APPIA-GULP-PRODE 2001, Joint Conference on Declarative Programming},
  pages     = {149--163},
  year      = {2001},
  url       = {https://web.archive.org/web/20040330204901id_/http://www.di.uevora.pt:80/~agp01/finals/22.pdf}
}
```

### House-style LaTeX `\bibitem` entries (for `paper/paired-return.tex`)

```latex
\bibitem{adams} Robin Adams. \href{https://tlca.di.unito.it/opltlca/problem23.pdf}{Problem \#23: Expansion Postponement for Pure Type Systems}. \emph{TLCA List of Open Problems}, updated 4 February 2014 (dated 1992).
\bibitem{adams2006} Robin Adams. \href{https://doi.org/10.1017/S0956796805005770}{Pure type systems with judgemental equality}. \emph{Journal of Functional Programming} 16(2):219--246, 2006.
\bibitem{barendregt} Henk Barendregt. Lambda calculi with types. In \emph{Handbook of Logic in Computer Science}, vol.~2, pp.~117--309. Oxford University Press, 1992.
\bibitem{barthe} Gilles Barthe. \href{https://doi.org/10.1017/S0956796899003573}{Type-checking injective pure type systems}. \emph{Journal of Functional Programming} 9(6):675--698, 1999.
\bibitem{bc} Gilles Barthe and Thierry Coquand. \href{https://doi.org/10.1017/S0956796803004726}{Remarks on the equational theory of non-normalizing pure type systems}. \emph{Journal of Functional Programming} 16(2):137--155, 2006 (online 2003).
\bibitem{bhs} Gilles Barthe, John Hatcliff, and Morten Heine B. S{\o}rensen. \href{https://doi.org/10.1016/S0304-3975(00)00373-X}{An induction principle for pure type systems}. \emph{Theoretical Computer Science} 266(1--2):773--818, 2001.
\bibitem{gr-entcs} Francisco Guti{\'e}rrez and Blas C. Ruiz. \href{https://doi.org/10.1016/S1571-0661(04)80848-X}{Cut elimination in a class of sequent calculi for pure type systems}. \emph{ENTCS} 84:105--116, 2003.
\bibitem{gr-icalp} Francisco Guti{\'e}rrez and Blas C. Ruiz. \href{https://doi.org/10.1007/3-540-45061-0_74}{Expansion postponement via cut elimination in sequent calculi for pure type systems}. In \emph{ICALP 2003}, LNCS 2719, pp.~956--968. Springer, 2003.
\bibitem{hurkens} Antonius J. C. Hurkens. \href{https://doi.org/10.1007/BFb0014058}{A simplification of Girard's paradox}. In \emph{TLCA 1995}, LNCS 902, pp.~266--278. Springer, 1995.
\bibitem{jiamo} jiamo. \href{https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/docs/goal/evidence/M29-EP-NOTE.md}{Levels, expansion postponement and syntax-directed typing for stratified PTSs}. Lean~4 repository \texttt{jiamo/lambda-computability}, commit \texttt{5474f4f}, October 2026.
\bibitem{ldm} St{\'e}phane Lengrand, Roy Dyckhoff, and James McKinna. \href{https://doi.org/10.2168/LMCS-7(1:6)2011}{A focused sequent calculus framework for proof-search in pure type systems}. \emph{Logical Methods in Computer Science} 7(1:6):1--35, 2011.
\bibitem{poll} Erik Poll. \href{https://doi.org/10.1017/S095679689700292X}{Expansion postponement for normalising pure type systems}. \emph{Journal of Functional Programming} 8(1):89--96, 1998.
\bibitem{pollack92} Randy Pollack. \href{https://www.lfcs.inf.ed.ac.uk/research/types-bra/proc/proc92.ps.gz}{Typechecking in pure type systems}. In \emph{Informal Proceedings of the 1992 Workshop on Types for Proofs and Programs}, B{\aa}stad, pp.~271--288, 1992.
\bibitem{pollack94} Robert Pollack. \href{https://era.ed.ac.uk/bitstream/handle/1842/504/Pollack_pdf?isAllowed=y&sequence=2}{The theory of LEGO: a proof checker for the Extended Calculus of Constructions}. PhD thesis, University of Edinburgh, 1994.
\bibitem{siles} Vincent Siles. \href{https://www.lix.polytechnique.fr/~vsiles/papers/thesis.pdf}{Investigation on the typing of equality in type systems}. PhD thesis, {\'E}cole Polytechnique, 2010.
\bibitem{sh} Vincent Siles and Hugo Herbelin. \href{https://doi.org/10.1017/S0956796812000044}{Pure type system conversion is always typable}. \emph{Journal of Functional Programming} 22(2):153--180, 2012.
\bibitem{song} Fangmin Song. \href{https://doi.org/10.1007/BF02947207}{The expansion postponement in pure type systems}. \emph{Journal of Computer Science and Technology} 12(6):555--563, 1997.
\bibitem{vbjmp} L. S. van Benthem Jutting, James McKinna, and Robert Pollack. \href{https://doi.org/10.1007/3-540-58085-9_71}{Checking algorithms for pure type systems}. In \emph{TYPES 1993}, LNCS 806, pp.~19--61. Springer, 1994.
\bibitem{howe} Douglas J. Howe. \href{https://hdl.handle.net/1813/6660}{The computational behaviour of Girard's paradox}. Cornell University, TR 87-820, 1987.
\bibitem{reinhold} Mark B. Reinhold. \href{https://hdl.handle.net/1721.1/149683}{Typechecking is undecidable when `Type' is a type}. MIT/LCS/TR-458, 1989.
\bibitem{ch} Thierry Coquand and Hugo Herbelin. \href{https://doi.org/10.1017/S0956796800000952}{A-translation and looping combinators in pure type systems}. \emph{Journal of Functional Programming} 4(1):77--88, 1994.
\bibitem{severi} Paula Severi. \href{https://doi.org/10.1006/inco.1998.2708}{Type inference for pure type systems}. \emph{Information and Computation} 143(1):1--23, 1998.
\bibitem{thire} Fran{\c c}ois Thir{\'e}. \href{https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/thire-phd20.pdf}{Interoperability between proof systems using the logical framework Dedukti}. PhD thesis, Universit{\'e} Paris-Saclay, 2020.
\bibitem{ruiz} Blas C. Ruiz Jim{\'e}nez. \href{https://web.archive.org/web/20070216003722id_/http://www.dsic.upv.es:80/~wflp2000/paper26.ps.gz}{Expansion postponement problem for pure type systems with universes}. In \emph{WFLP 2000}, pp.~210--224, 2000.
\bibitem{br} Gilles Barthe and Blas C. Ruiz Jim{\'e}nez. \href{https://web.archive.org/web/20040330204901id_/http://www.di.uevora.pt:80/~agp01/finals/22.pdf}{Tipos principales y cierre semi-completo para sistemas de tipos puros extendidos (trabajo en desarrollo)}. In \emph{APPIA-GULP-PRODE 2001}, pp.~149--163, 2001.
```

---

## Proposed related-work paragraph (for `paper/paired-return.tex`)

> Pollack credits Barendregt with asking the question in 1990 \cite{pollack94}. We follow Pollack's Table 7 and Conjecture 3.1 \cite{pollack92} and Poll's Problem 5 \cite{poll}. The expansion arrow on the TLCA sheet \cite{adams} runs the other way. Song \cite{song} proved that postponement is equivalent to subject reduction at sort assignments (Theorem 2.4). His positive result for semi-full systems changes the abstraction rule (Lemma 4.8). Ruiz Jiménez \cite{ruiz} identified a missing product premise in the substitution argument for Poll's normalizing-types result. Other positive results use normalization or level hypotheses \cite{bhs,jiamo,thire}, a classification rule \cite{barthe}, or delayed checking \cite{siles}. Gutiérrez and Ruiz relate postponement to cut elimination \cite{gr-icalp,gr-entcs}. Building on Hurkens's paradox \cite{hurkens} and the indexed looping construction \cite{bc}, we give a closed product in the one-sort system with $\star:\star$. Under the traditional abstraction rule neither this product nor any of its reducts has a reduction-only type.

---

## Recommendations for `#145` and remaining uncertainties

- **Attribution guidance for `#145`:**
  1. Credit the 1990 question to Barendregt as recalled by Pollack. Cite Pollack (1992, 1994), Poll (1998, Problem 5) and the Adams listing separately. Describe the arrow difference without assuming editorial intent.
  2. Credit Hurkens for the universe construction and Barthe–Coquand for the specific annotated family. For the earlier history, distinguish the Meyer–Reinhold proposal from Howe's analysis, Reinhold's correction and the Coquand–Herbelin result. Avoid attributing an annotated fixed-point theorem to Meyer–Reinhold. For the substitution proof issue, cite Ruiz Jiménez, WFLP 2000, file pp. 2 and 8.
  3. Explicitly note that $\lambda\star$ satisfies Barthe's definitions of functional, weakly injective, injective, persistent, full, semi-full, and M-injective (and Pollack's DTP), making the separation between Barthe's classification-based $\vdash_{\mathrm{ep}}$ and traditional $\vdash_R$ airtight.
  4. State that the checked sources yielded no prior answer to either question. Leave any priority claim open. Attribute the normalization result to Poll as stated, with the sketch qualification above wherever the proof matters.
  5. Replace the earlier access caveat about Song with Theorem 2.4, Theorem 3.8, Lemma 4.8 and Theorem 4.9. Attribute the criterion to Song. Distinguish it from the failure witnessed here. Keep the ICALP caveat for pp. 958–968.
- **Remaining uncertainties:**
  - The 1994 checking article, the full Málaga theses and the exact ICALP translation remain the main access limits.
  - This review does not assess minimality of a counterexample or claim a general translation of the result to a sequent calculus. ENTCS 84 already gives a separate route to failure of its strict CE in the same specification.

---

## Independent reader verification

### First survey

The [first survey](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/3166447bbe873225a4952e55d773c448a53fa4cc) reports an independent audit of the original source list and bibliography, including raw PostScript coordinates and rendered pages. The next five items record those earlier corrections.

The first reader found no conflicting prior result among those sources and recommended a bounded statement about the search.

1. **Pollack (1992) $\mathrm{Sort}^T$ vs. $\mathrm{Sort}_T$:** Corrected `sf-lda`/`sdsf-lda` in the comparison table and source entry from $B \notin \mathrm{Sort}_T$ (typedsorts, Def. 4.3, p. 284) to $B \notin \mathrm{Sort}^T$ (topsorts, p. 283), verified by dvips glyph y-coordinates on pp. 283–284 and 286; separated `SFTS` (`sf-conv` + $\Gamma \vdash_{\mathrm{sf}} A : s$) from `SDSFTS` ($\Gamma \vdash_{\mathrm{sdsf}} A :_{\twoheadrightarrow} s$).
2. **Siles (2010) Theorem 2.4.2 and Figure 2.7:** Corrected the premise of Theorem 2.4.2 (printed p. 53 / PDF p. 61) from $\Gamma \vdash_d m : A$ (the sequent calculus Theorem 2.4.1 on printed p. 51) to ordinary natural deduction $\Gamma \vdash m : A$, and listed all five premises of Figure 2.7's delayed abstraction rule $\Pi r_d$.
3. **Notation disambiguation for $\vdash_R$:** Added an explicit disambiguation note separating this repository's unchecked $\vdash_R$ from Barthe/BHS's checked $\vdash_{\mathrm{red}}$ and used $\vdash_{\mathrm{red}}$ consistently for checked reduction throughout.
4. **Page ranges, dates, and exact attributions:** Corrected Pollack (1992) Table 5 (p. 276) and §4 (pp. 283–287), Pollack (1994) §4.7 (printed pp. 87–92, PDF pp. 98–103), Chapter 5 (printed pp. 93–129, §5.1 pp. 93–117), Example 4.10 (applies to both $\vdash_{\mathrm{red}}$ and $\vdash_{\mathrm{RED}}$, pp. 88–89), and Definition 4.11 + Lemma 4.12 (pp. 89–90); Poll (1998) author vs. JFP page pairs; Barthe (1999) Def. 2 (p. 677), Defs. 26–28 (pp. 690–691), Appendix (pp. 694–697), Fact 30 (p. 695), M-injective scaling remark (p. 697), and Figure 3's modified `(product)` rule; Adams (2006) Theorems 4.5–4.6 (pp. 237–238) and pp. 239–240; Siles (2010) p. 37 quotation accuracy; Siles & Herbelin (2012) page count (28 pp.); Lengrand–Dyckhoff–McKinna (2011) date (22 March 2011), page range (pp. 1–35), title hyphenation (`Proof-Search`), and BibTeX `number = {1:6}`; Barthe & Coquand (2006) Proposition 16 and Theorem 17 (pp. 147–148); and Villatoro `2612.00120v1` full title.
5. **Bibliography and related-work paragraph:** Added `\bibitem{jiamo}` and matching BibTeX entry, standardized sentence case in `\bibitem{pollack94}`, standardized spelling and LaTeX `---` dashes, and tightened BHS to "strong normalization of types of the diagonal closure."

### Independent extension

Two additional read-only readers checked the closest sources on 16 December. One compared Pollack, Poll, Barthe, Barthe–Hatcliff–Sørensen, the looping constructions and the audit. The other checked cut elimination, Siles, Lengrand–Dyckhoff–McKinna, Thiré and the all-reduct quantifier. Their checks led to the following corrections and clarifications.

- The appendix of Barthe 1999 suggests an M-injective extension. It does not prove it. The seed uses unchecked reduction.
- A proposed directed reading of Lemma 4.4(2) was withdrawn after checking the PostScript against Pollack's p. 275 notation. The conclusion uses conversion. For the WSR inference, Lemma 4.12 states WSR implies EP, so its contrapositive takes **failure of EP to failure of WSR**.
- A proposed p. 111 reference for Theorem 5.2 treats a page footer as a header. The ENTCS page break after p. 111 precedes §5. Theorem 5.2 is on p. 112 (PDF page 8). Theorems 5.4 and 5.5 cover further cases. The ICALP abstract supports one implication. The review also distinguished the proof-search proviso, the delayed product and the well-structured derivation hypothesis.
- A reader proposed reading $\equiv$ in Corollary 3.6 as β-equality. This would not yield the authors' contradiction, since $a\,v$ is β-equal to the normal $w$. Compare §2 p. 108, the distinction just before Lemma 3.5 on p. 109 and the explicit weakening of the rule in §6 p. 115. The comparison above uses the authors' strict rule and spells out the type reductions for both examples. A subsequent check of the publisher's p. 106 confirms α-conversion. The reader withdrew the β-equality reading for ENTCS. Both readings of the separate ICALP preview agree on its explicit $=_\beta$ guard.
- Both readers checked the WFLP 2000 restriction on file p. 6 and the substitution objection on p. 8. One also checked the 2001 proceedings paper's Theorem 4.7 and §5 against the separate work in preparation.
- Another read of all nine Song pages confirmed the ordinary premise of EP, the arbitrary-table equivalence, the changed abstraction and the checked/unchecked distinction. The reader flagged the stray $A'$ in Theorem 4.10(II). The reader took Definition 2.1 and the first two rules on p. 556 to use single steps. Magnifying the original scan shows the extra arrowhead in all three. Compare the symbol key on p. 555, the checked rule on p. 556 and the contrasting single step in Corollary 3.5 on p. 558. We use multi-step reduction. The one-step SR property alone would give the same criterion by iteration.
- The Song reader independently checked the old-type premise of `Exp*`, the test with $U$ and the strict inclusions given the audited result. The sequent reader checked both normal examples and requested that the sort premise for the fresh declaration be explicit. The derivation now displays it and uses the full LOPSTR rule set. The ICALP comparison remains conditional.
- No reader supplied a conflicting traditional-rule proof or counterexample. These source checks do not certify inaccessible texts, a proof of priority or any further Lean result.
