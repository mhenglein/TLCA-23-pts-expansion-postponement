# Prior work and priority assessment for the paired-return counterexample

16 December 2026 · [Issue 144](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/144) · [Issue 139](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/139) · [Audited result](../reviews/paired-return-audit.md) · [Baseline `2f9a405`](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/2f9a4059c838d8634364f3beaff5a0b2c7caa43e)

## Executive verdict

1. **Unrestricted expansion postponement under the traditional abstraction rule.** Across the published papers, proceedings, theses, preprints, open-problem lists, and public formalizations inspected through 16 December 2026, **no prior proof or refutation of historical expansion postponement for arbitrary pure type systems under the traditional abstraction rule was found**, and **no inspected result implies either a positive or a negative answer for $\lambda\star$ without modifying the abstraction rule or adding a normalization or stratification hypothesis**.
2. **All-reduct failure and weak subject reduction.** The audited counterexample gives a closed product $M$ (and the shorter two-lambda witness $Z : M$ in [paired-return-short.md](paired-return-short.md)) in the single-sort system $\lambda\star = (\{\star\}, \{(\star,\star)\}, \{(\star,\star,\star)\})$ with $\vdash_D M : \star$ such that **no $\beta$-reduct of $M$ (including $M$ itself) has any reduction-only ($\vdash_R$) type**. Since the construction starts from a closed seed $M_0$ with $\vdash_R M_0 : \star$ and $M_0 \twoheadrightarrow M$, this simultaneously refutes:
   - historical expansion postponement for unchecked reduction ($\vdash_R$ in this repository's notation; written $\vdash_r$ in Pollack 1992, Poll 1998, and Barthe 1999, and $\vdash_{\mathrm{RED}}$ in Pollack 1994 — Pollack 1992 Conjecture 3.1, Poll 1998 Problem 5, Barthe 1999 Open Problem 16);
   - expansion postponement for checked reduction (written $\vdash_{\mathrm{red}}$ in Pollack 1994 Definition 4.11 and $\vdash_R^{\mathrm{chk}}$ below / $\vdash_R$ in Barthe 1999 Definition 15 and Barthe–Hatcliff–Sørensen 2001 Problem 59), since $\vdash_{\mathrm{red}} \subseteq \vdash_{\mathrm{RED}}$;
   - weak subject reduction (WSR) for both $\vdash_{\mathrm{RED}}$ and $\vdash_{\mathrm{red}}$ (Poll 1998 Problem 6; Pollack 1994 Definition 4.11 observations & Lemma 4.12, pp. 89–90), strictly beyond Pollack's Example 4.10 in CC (pp. 88–89), which refutes only *exact* subject reduction for $\vdash_{\mathrm{red}}$ and $\vdash_{\mathrm{RED}}$;
   - correctness of types for $\vdash_{\mathrm{RED}}$ in functional PTSs (Poll 1998 Problem 6, via the functional equivalence with EP, since $\lambda\star$ is functional);
   - literal readings of Pollack's Båstad 1992 semi-full remarks (p. 274 main text; p. 280 parenthetical) and Adams's abbreviated TLCA 23 attribution to Barthe for injective PTSs, because $\lambda\star$ satisfies all of **functional, weakly injective, injective, persistent, M-injective, full, semi-full, and DTP** (Pollack 1992, Def. 4.3; Barthe 1999, Def. 2, Defs. 26–29, Fact 30, pp. 677, 690–695).
3. **No claim of first discovery.** Because several historical texts remain inaccessible in full (notably Song 1997, Ruiz Jiménez 2000, Gutiérrez & Ruiz ICALP 2003, van Benthem Jutting–McKinna–Pollack 1994, Severi 1998, and HAL anti-bot-gated theses such as Thiré 2020), this survey **does not establish scholarly priority**. Manuscripts should report that the checked witness settles the stated traditional-rule problem and that no prior counterexample was found in the sources consulted, without claiming first discovery.

---

## Comparison of formulations and rule dimensions

**Notation disambiguation.** In this repository ([problem.md](../research/problem.md), [Rules.lean](../formal/FrontierResearch/Rules.lean#L69-L94)), $\vdash_R$ denotes the **unchecked** reduction-only relation (Pollack's $\vdash_{\mathrm{RED}}$, Poll's and Barthe's $\vdash_r$). In Barthe (1999, Def. 15) and Barthe–Hatcliff–Sørensen (2001, Prob. 59), uppercase $\vdash_R$ instead denotes **checked** reduction (Pollack's $\vdash_{\mathrm{red}}$), which adds a sort check $\Gamma \vdash_{\mathrm{red}} B : s$ to type reduction. Below we write $\vdash_R$ exclusively for this repository's unchecked relation and $\vdash_{\mathrm{red}}$ for checked reduction (noting $\vdash_{\mathrm{red}} \subseteq \vdash_R$).

To determine whether any earlier theorem conflicts with or implies our result, every candidate formulation must be checked along five axes: (1) whether context $\Gamma$, subject $m$, and requested type $A$ are preserved; (2) the direction of the reduction arrow in the final expansion step; (3) whether the reduction rule checks the reduced type; (4) the exact abstraction rule (traditional product premise vs. modified/classification/delayed premise); and (5) the specification or normalization hypothesis.

| Presentation / source | Context, subject, target | Final expansion / reduct direction | Reduction rule | Abstraction premise | Specification / normalization hypothesis | Verdict against $\lambda\star$ witness |
| --- | --- | --- | --- | --- | --- | --- |
| **Historical EP** ([problem.md](../research/problem.md), [Rules.lean](../formal/FrontierResearch/Rules.lean#L69-L94); Pollack 1992 Table 7 & Conj. 3.1; Pollack 1994 Def. 4.11 $\vdash_{\mathrm{RED}}$; Poll 1998 Def. 3 & Prob. 5; Barthe 1999 Def. 15 $\vdash_r$ & Prob. 16) | Same $\Gamma, m, A$ | $\Gamma \vdash_R m : A$ or $\exists B,s.\ \Gamma \vdash_R m : B \land \Gamma \vdash_R A : s \land A \twoheadrightarrow B$ (uniformly equivalent to $\exists B.\ A \twoheadrightarrow B \land \Gamma \vdash_R m : B$) | Unchecked: $\Gamma \vdash_R m : A \land A \twoheadrightarrow B \Rightarrow \Gamma \vdash_R m : B$ | Traditional: $\Gamma,x:A \vdash_R b : B$ and $\Gamma \vdash_R \Pi x:A.B : s$ in the **same** judgment | Arbitrary PTS (all $(S,\mathrm{Ax},\mathrm{Ru})$) | **Directly refuted** by $M$ (and $Z:M$) in $\lambda\star$; even all reducts lack any $\vdash_R$ type |
| **Checked-reduction EP** (Pollack 1994 §4.7 $\vdash_{\mathrm{red}}$; Barthe 1999 Def. 15 checked $\vdash_R$ & Prob. 16; Barthe–Hatcliff–Sørensen 2001 Prob. 59) | Same $\Gamma, m, A$ | $\exists B.\ A \twoheadrightarrow B \land \Gamma \vdash_{\mathrm{red}} m : B$ | Checked: adds $\Gamma \vdash_{\mathrm{red}} B : s$ to reduction | Traditional product premise in $\vdash_{\mathrm{red}}$ | Arbitrary PTS | **Directly refuted** ($\vdash_{\mathrm{red}} \subseteq \vdash_R$) |
| **Adams's printed TLCA 23 rule** ([problem23.pdf](https://tlca.di.unito.it/opltlca/problem23.pdf), 4 Feb 2014) | Same $\Gamma, m, A$ | Prints $\Gamma \vdash m : B$, $\Gamma \vdash B : s$, $B \twoheadrightarrow A$ (arrows reversed; checks old $B$) | Unchecked reduction $A \twoheadrightarrow B$ | Traditional | Arbitrary PTS | **Mismatch** (subsumed by reduction: `Rules.printed_iff`); already separated from historical EP by [C001](../research/claims/C001.md), and also defeated by $M$ on ordinary inputs |
| **Pollack semi-full systems** (Pollack 1992 Tables 10–11, pp. 284–286; Pollack 1994 Ch. 5) | Same $\Gamma, m$, type up to $\equiv$ (`SDSFTS`) | Conversion $A \equiv A'$ in `SDSFTS`, not Table 7 `RTS` | `SFTS` retains full `sf-conv`; `SDSFTS` uses syntax-directed reduction | Replaces $\Pi x:A.B : s$ by domain sorting ($\Gamma \vdash_{\mathrm{sf}} A : s$ in `SFTS`; $\Gamma \vdash_{\mathrm{sdsf}} A :_{\twoheadrightarrow} s$ in `SDSFTS`) plus $B \notin \mathrm{Sort}^T$ (not a topsort) and $\mathrm{Ru}(s,s_2,s_3)$ | Semi-full with DTP | **Rule mismatch** (changes abstraction rule); literal reading of Pollack 1992 pp. 274, 280 for Table 7 `RTS` is refuted by $\lambda\star$ |
| **Classification-based EP** (Barthe 1999 Fig. 3, Def. 22, Prop. 24, pp. 685–689; Appendix pp. 694–697) | Same $\Gamma, m$, type $A \twoheadrightarrow A'$ | $\Gamma \vdash_{\mathrm{cl}} m : A \Rightarrow \exists A'.\ \Gamma \vdash_{\mathrm{ep}} m : A' \land A \twoheadrightarrow A'$ | Unchecked reduction in $\vdash_{\mathrm{ep}}$ | **Classification-based**: $\Gamma,x:A \vdash_{\mathrm{ep}} b : B$ with side condition $\mathrm{elmt}(\Gamma \mid \lambda x:A.b)\downarrow$ (no product sorting premise; `(product)` also modified) | Injective PTSs (Prop. 24; scaled to M-injective in Appendix p. 697), explicitly including $\lambda\star$ (pp. 690, 695) | **Rule mismatch**; compatible with our counterexample and proves Prop. 24 cannot transfer back to traditional abstraction on $\lambda\star$ |
| **Normalizing-types EP** (Poll 1998 Thm. 12 & intended Cor. 13; BHS 2001 Thm. 60 & Cor. 61; Gutiérrez–Ruiz 2003 ENTCS 84 Thm. 5.2; [C017](../research/claims/C017.md) via Villatoro 2026 K-extension) | Same $\Gamma, m$, type $A \twoheadrightarrow A'$ | $A \twoheadrightarrow A'$ (note Poll 1998 prints typo $A' \twoheadrightarrow A$ in Cor. 13; Thm. 12 gives $A' = \mathrm{nf}(A)$) | Unchecked ($\vdash_R$, Poll; C017) or checked ($\vdash_{\mathrm{red}}$, BHS) | Traditional | Weak normalization of assigned types (Poll), strong normalization of types of diagonal closure (BHS Cor. 61), normalization + $\Pi$-independence (GR03), system-wide WN (C017) | **Hypothesis mismatch**; compatible because $\lambda\star$ is non-normalizing |
| **Delayed-typing EP** (Siles 2010 Fig. 2.7, Thm. 2.4.2, printed p. 53 / PDF p. 61; Coq `dn_typ_alt.v`) | Same $\Gamma, m$, type $A \twoheadrightarrow A'$ | $\Gamma \vdash m : A \Rightarrow \exists A'.\ A \twoheadrightarrow A' \land \Gamma \vdash_{d\,\mathrm{ep}} m : A'$ (ordinary natural-deduction premise; sequent version is Thm. 2.4.1, printed p. 51) | Unchecked reduction | **Delayed abstraction** ($\Pi r_d$): premises $\Gamma \vdash_{d\,\mathrm{ep}} A : s_1$, $\Gamma,x:A \vdash_{d\,\mathrm{ep}} M : B$, $\Gamma,x:A \vdash_{d\,\mathrm{ep}} B' : s_2$, $B' \twoheadrightarrow_\beta B$, $(s_1,s_2,s_3) \in \mathrm{Rel}$ | Arbitrary PTS | **Rule mismatch**; Siles explicitly notes (pp. 50–51, 54) that removing delay fails at Pollack's abstraction barrier |
| **Stratified / rank / parity-restricted EP** (`jiamo` 2026 `PTSExpansionLevels.lean`; this repo [C014](../research/claims/C014.md), [C034](../research/claims/C034.md), [C036](../research/claims/C036.md), [C045](../research/claims/C045.md), [C048](../research/claims/C048.md)) | Same $\Gamma, m, A$ | Historical EP | Unchecked $\vdash_R$ | Traditional | Level stratification, rank inequalities, or no odd closed rule walk reaching an active sort | **Hypothesis mismatch**; compatible because $\star:\star$ and $(\star,\star,\star)$ violate stratification and create an active odd self-loop |

---

## Source-by-source review

Every source below was checked directly on 16 December 2026 (confirming and extending the 13 December 2026 source notes in [sources/README.md](../sources/README.md)). Where a full PDF or PostScript file was inspected locally outside the checkout, its SHA-256 digest is recorded for reproducibility.

### 1. Problem formulation and classical 1990s literature

1. **Randy Pollack (July 1992)**, *Typechecking in Pure Type Systems*, Informal Proceedings of the 1992 Workshop on Types for Proofs and Programs (Båstad, Sweden), pp. 271–288.
   - **Stable link:** [proc92.ps.gz](https://www.lfcs.inf.ed.ac.uk/research/types-bra/proc/proc92.ps.gz) (decompressed `proc.ps` SHA-256 `068beee9b6522e22cb0e32b280e0f88903949c71ab550c18d9698f356a3b7094`, matching [sources/sha256.txt](../sources/sha256.txt)).
   - **Checked locations:** Retraction (p. 271), §1.3 (p. 274), Table 5 (p. 276), Tables 6–7 & Conjecture 3.1 (pp. 279–280), §4 (pp. 283–287: Defs. 4.1–4.2 & Lemma 4.1 on p. 283; Table 10 `SFTS`, Def. 4.3, & Lemma 4.2 on p. 284; Lemmas 4.3–4.4 on pp. 285–286; Table 11 `SDSFTS` on p. 286).
   - **Exact hypotheses & content:** Retracts an earlier Båstad claim of EP for functional PTSs after Erik Poll identified an error. Table 6 splits conversion into reduction and expansion (with the new type sorted and reducing to the old); Table 7 defines `RTS` ($\vdash_r$) with the traditional `r-lda` rule requiring $\Gamma \vdash_r \Pi x:A.B : s$. Conjecture 3.1 states: if $\Gamma \vdash M : A$ then $\exists A'$ with $A \twoheadrightarrow A'$ and $\Gamma \vdash_r M : A'$. A main-text sentence on p. 274 ("This class also has the Expansion Postponment property") and a parenthetical remark on p. 280 state that semi-full PTSs have EP, but Section 4 actually replaces `lda` by `sf-lda` (Table 10, `SFTS`, requiring $B \notin \mathrm{Sort}^T$, i.e., not a topsort) and proves completeness of `SDSFTS` (Table 11) up to **conversion** (Lemma 4.4), never deriving Table 7's `r-lda` product premise.
   - **Verdict:** **Target problem (Conjecture 3.1 directly refuted).** Because $\lambda\star$ is full (hence semi-full) and has DTP (Def. 4.3, p. 284), the counterexample also refutes any literal reading of the pp. 274/280 semi-full remarks as applying to Table 7 `RTS`.

2. **L. S. van Benthem Jutting, James McKinna, and Robert Pollack (1994)**, *Checking Algorithms for Pure Type Systems*, in *Types for Proofs and Programs (TYPES 1993)*, LNCS 806, pp. 19–61.
   - **Stable link:** [doi:10.1007/3-540-58085-9_71](https://doi.org/10.1007/3-540-58085-9_71) (Springer paywalled; verified bibliographic metadata via Crossref and citations in Pollack 1994, Poll 1998, Barthe 1999, Lengrand–Dyckhoff–McKinna 2011).
   - **Exact hypotheses & content:** Establishes equivalence between $\vdash_{\mathrm{conv}}$ and the split reduction/expansion system $\vdash_{\mathrm{er}}$ (cited as Lemma 16 in Poll 1998, author p. 1 / JFP p. 90, and in Pollack 1994, p. 88), presents syntax-directed checking algorithms for functional and semi-full subclasses using modified/auxiliary abstraction premises, and observes that expansion postponement is relative to the chosen set of inference rules (cited by Barthe 1999, p. 684).
   - **Verdict:** **Rule mismatch / background.** Does not prove or refute EP under the traditional abstraction rule. (Full text inaccessible; verified via Springer metadata and multiple primary citations.)

3. **Robert Pollack (1994)**, *The Theory of LEGO: A Proof Checker for the Extended Calculus of Constructions*, PhD thesis, University of Edinburgh (CST-115-94 / ECS-LFCS-94-302).
   - **Stable link:** [Edinburgh Research Archive PDF](https://era.ed.ac.uk/bitstream/handle/1842/504/Pollack_pdf?isAllowed=y&sequence=2) (SHA-256 `8b988e5eab9baf96199c2ce9f7dd824bec828cff74d92c7fdee1dcfe8c318a38`, matching [sources/sha256.txt](../sources/sha256.txt)).
   - **Checked locations:** §4.7 (printed pp. 87–92, PDF pp. 98–103): checked `TRED` / $\vdash_{\mathrm{red}}$ (p. 87), Example 4.10 & unchecked `TRED`/`TEXP` / $\vdash_{\mathrm{RED}}$ (pp. 88–89), Definition 4.11 & observations (p. 89), Lemma 4.12 (p. 90), Lemma 4.13 & Footnote 4 (pp. 91–92); Chapter 5 on semi-full PTSs (printed pp. 93–129, PDF pp. 104–140; §5.1 printed pp. 93–117, PDF pp. 104–128).
   - **Exact hypotheses & content:** Distinguishes checked reduction $\vdash_{\mathrm{red}}$ from unchecked reduction $\vdash_{\mathrm{RED}}$. **Example 4.10** shows $\vdash_{\mathrm{red}}$ (p. 88) — and explicitly also $\vdash_{\mathrm{RED}}$ (p. 89) — lacks *exact* subject reduction even in CC: in $G = [A:\star][F:\Pi Y:\star.Y]$, writing $I = \lambda X:\star.X$, $G \vdash_{\mathrm{red}} F(I\,A) : (I\,A)$ is derivable, whereas contracting the subject gives $F\,A$, whose only $\vdash_{\mathrm{red}}$-type is $A$. Pollack immediately asks whether $\vdash_{\mathrm{red}}$ satisfies *weak* SR (p. 88), shows EP $\Rightarrow$ weak SR in the observations after Definition 4.11 (p. 89) and weak SR $\Rightarrow$ EP in Lemma 4.12 (p. 90) for both $\vdash_{\mathrm{red}}$ and $\vdash_{\mathrm{RED}}$, and explains why his 1992 Båstad claim failed (Footnote 4, p. 91: $\vdash_{\mathrm{red}}$ has type correctness while $\vdash_{\mathrm{RED}}$ has predicate reduction, and neither obviously has both). Drops the 1992 semi-full EP claim in Chapter 5.
   - **Verdict:** **Target problem (Definition 4.11 refuted for both $\vdash_{\mathrm{RED}}$ and $\vdash_{\mathrm{red}}$).** Our witness $M_0 \twoheadrightarrow M$ goes strictly beyond Example 4.10 by refuting **weak** subject reduction (and all-reduct typability) in $\lambda\star$.

4. **Fangmin Song (November 1997)**, *The expansion postponement in Pure Type Systems*, Journal of Computer Science and Technology 12(6), pp. 555–563.
   - **Stable link:** [doi:10.1007/BF02947207](https://doi.org/10.1007/BF02947207) (Springer subscription preview verified; JCST portal gated by CAPTCHA, not bypassed).
   - **Exact hypotheses & content:** The publisher abstract states that the paper presents "a set of necessary and sufficient conditions for this problem and a set of sufficient conditions for it" and "some properties for pure type systems without the expansion rule." Cited by Siles (2010, printed p. 36, bibliography p. 119) when introducing EP as an open problem and by Thiré (2020) via OpenAlex citation metadata. Neither citing thesis attributes a solution or counterexample of unrestricted EP to Song.
   - **Verdict:** **Unverified full text (access limitation).** Abstract and secondary citations indicate characterizations and sufficient conditions rather than a refutation, but because the full text could not be inspected, no priority claim over Song's conditions can be made.

5. **Erik Poll (January 1998)**, *Expansion postponement for normalising pure type systems*, Journal of Functional Programming 8(1), pp. 89–96.
   - **Stable link:** [doi:10.1017/S095679689700292X](https://doi.org/10.1017/S095679689700292X); [Kent author PDF](https://kar.kent.ac.uk/21695/1/expansion_postponement_for_normalising_poll.pdf) (SHA-256 `a11e4ef0159c663ef4a7f07dc73ae2ac37493fdfbe455e6ae21a55da88764779`) and [JFP PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7012C229AB8920E2241988163C817B51/S095679689700292Xa.pdf/div-class-title-expansion-postponement-for-normalising-pure-type-systems-div.pdf) (SHA-256 `80f687737e932f04e334849460a0044407578eec09278e7b6189dc9c54250c21`).
   - **Checked locations:** Definitions 1 & 3, Theorem 2, Open Problems 5 & 6 (author pp. 2–4, JFP pp. 90–92); Definition 7 ($\vdash_{\mathrm{nf}}$), Lemma 10, Theorems 11–12, Corollary 13 (author pp. 4–6, JFP pp. 92–94); Definition 14 ($\vdash_{\mathrm{sd}}$) & Theorem 15 (author p. 7, JFP p. 95); Open Problem 16 (author p. 8, JFP p. 96).
   - **Exact hypotheses & content:** States the canonical form of **Open Problem 5 (EP)** for arbitrary PTSs under the traditional abstraction rule and unchecked reduction $\vdash_r$: $\Gamma \vdash a : A \Rightarrow \exists A'.\ A \twoheadrightarrow A' \land \Gamma \vdash_r a : A'$. States **Open Problem 6** (WSR and CT for $\vdash_r$) and notes EP $\Leftrightarrow$ WSR for all PTSs and EP $\Leftrightarrow$ CT for functional PTSs. Proves Theorem 12 ($\Gamma \vdash c : C \Rightarrow \Gamma \vdash_{\mathrm{nf}} c : \mathrm{nf}(C)$) under the hypothesis that **every assigned type has a $\beta$-normal form**. Two documented subtleties in Poll's paper: (a) Corollary 13 prints the reversed arrow $A' \twoheadrightarrow A$ in both the author and JFP PDFs, whereas Theorems 8 and 12 actually yield $A \twoheadrightarrow \mathrm{nf}(A) = A'$ matching Problem 5; (b) as noted in [sources/README.md](../sources/README.md#a-product-premise-in-polls-proof) and `jiamo` (2026), Poll's brief proof sketch for Lemma 10 (substitution for $\vdash_{\mathrm{nf}}$) omits how the abstraction product premise $\Pi y:C\sigma.\,\mathrm{nf}(B\sigma) : s$ is recovered before Theorem 11 (SR for $\vdash_{\mathrm{nf}}$). (An independent Lean-checked route for weakly normalizing PTSs via binary marks is recorded in [C017](../research/claims/C017.md).)
   - **Verdict:** **Target problem (Problems 5 & 6 directly refuted for arbitrary/functional PTSs); positive result (Theorem 12 / intended Corollary 13) is compatible** because $\lambda\star$ does not have normalizing types.

6. **Paula Severi (May 1998)**, *Type Inference for Pure Type Systems*, Information and Computation 143(1), pp. 1–23 (and 1996 Eindhoven PhD thesis, [doi:10.6100/IR461540](https://doi.org/10.6100/IR461540)).
   - **Stable link:** [doi:10.1006/inco.1998.2708](https://doi.org/10.1006/inco.1998.2708).
   - **Exact hypotheses & content:** Gives a syntax-directed type inference system for functional PTSs using an auxiliary derivability relation $\vdash_{\mathrm{fun}}$ in the second premise of abstraction (as explicitly summarized in Barthe 1999, §6.2, p. 693).
   - **Verdict:** **Rule mismatch.** Uses a modified abstraction premise for syntax-directed inference, not traditional $\vdash_R$ EP. (Full article paywalled; verified via Crossref and Barthe 1999 §6.2.)

7. **Gilles Barthe (November 1999)**, *Type-checking injective pure type systems*, Journal of Functional Programming 9(6), pp. 675–698. (Note: the TLCA 23 sheet misprints the year as 1998.)
   - **Stable link:** [doi:10.1017/S0956796899003573](https://doi.org/10.1017/S0956796899003573); [Cambridge PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7F96FF1C8E04E3C4932AA574FFBD219A/S0956796899003573a.pdf/div-class-title-type-checking-injective-pure-type-systems-div.pdf) (SHA-256 `02f7a0839e34ae69c43772aa98d0a5cd60c6ff513985bee824fc9f3982cc0f47`, matching [sources/sha256.txt](../sources/sha256.txt)).
   - **Checked locations:** Abstract (p. 675), §2 Definition 2 (p. 677), §3.2 Definition 15 & Open Problem 16 (p. 684), §4 Figure 3 ($\vdash_{\mathrm{cl}}$) & Proposition 18 (pp. 685–686), §5.2 Definition 22 ($\vdash_{\mathrm{ep}}$) & Proposition 24 (p. 689), §6.1 specification $\ast$ and Definitions 26–28 (pp. 690–691; Fig. 6 p. 692), Appendix pp. 694–697 (Definition 29 p. 694, Fact 30 p. 695, Proposition 32 pp. 696–697, M-injective EP remark p. 697).
   - **Exact hypotheses & content:** Explicitly distinguishes traditional EP (Open Problem 16, p. 684, for both checked $\vdash_{\mathrm{red}}$ and unchecked $\vdash_r$, noting that induction fails at the second premise of abstraction) from his **classification-based** system $\vdash_{\mathrm{cl}}$ (Figure 3, p. 686), where abstraction drops the product-sorting premise in favor of the syntactic side condition $\mathrm{elmt}(\Gamma \mid \lambda x:A.b)\downarrow$ (and `(product)` also uses $\mathrm{sort}(\Gamma \mid A)$). Proposition 18 shows $\vdash_{\mathrm{cl}}$ has the same derivable judgments as $\vdash$ for injective PTSs, and Proposition 24 proves EP for the reduction-only version $\vdash_{\mathrm{ep}}$ of **Figure 3** (with an Appendix remark on p. 697 that Propositions 21 and 24 scale up to M-injective PTSs), explicitly echoing van Benthem Jutting et al. (1994) that "expansion postponement is relative to a set of rules rather than to a derivability relation" (p. 684). Crucially, Barthe explicitly displays the one-sort specification $\ast = (\{\ast\}, \{(\ast,\ast)\}, \{(\ast,\ast,\ast)\})$ on p. 690 and calls $\ast$ injective in the proof of Fact 30 (p. 695); directly checking Barthe's Definitions 2 and 26–29 confirms that $\lambda\star$ satisfies functional, weakly injective, injective, persistent, full, semi-full, and M-injective.
   - **Verdict:** **Rule mismatch (critical separation).** Proposition 24 holds for $\vdash_{\mathrm{ep}}$ on $\lambda\star$ and does **not** contradict our counterexample; conversely, our counterexample proves concretely that Proposition 24 **cannot** be transferred back to the traditional abstraction rule even on the simplest injective specification $\lambda\star$.

### 2. Post-1999 developments: induction principles, sequent calculi, delayed typing, and TLCA 23

8. **Blas C. Ruiz Jiménez (2000)**, *Expansion Postponement Problem for Pure Type Systems with Universes*, WFLP 2000, pp. 210–224; and *Sistemas de Tipos Puros Extendidos y con Tipos en Forma Normal*, VII APPIA-GULP-PRODE (2000).
   - **Stable links:** [DBLP record (WFLP 2000)](https://dblp.org/rec/conf/wflp/Ruiz-Gimenez00.html); [APPIA-GULP-PRODE 2000 abstract](https://www.programmazionelogica.it/2000/12/xv-vii-appia-gulp-prode-2000-la-habana-cuba/).
   - **Exact hypotheses & content:** Studies extended PTSs with universe/cumulativity relations ($\gamma$PTSs) and normal-form type presentations; cited by Adams (2006, p. 239) as background on $\gamma$PTSs, not as a solution to unrestricted PTS EP.
   - **Verdict:** **Unverified full text / different setting (access limitation).** Available abstracts and citations do not claim a solution for arbitrary ordinary PTSs.

9. **Gilles Barthe, John Hatcliff, and Morten Heine B. Sørensen (September 2001)**, *An induction principle for pure type systems*, Theoretical Computer Science 266(1–2), pp. 773–818.
   - **Stable link:** [doi:10.1016/S0304-3975(00)00373-X](https://doi.org/10.1016/S0304-3975%2800%2900373-X) (recorded and inspected earlier in [sources/README.md](../sources/README.md#limits-of-related-results)).
   - **Exact hypotheses & content:** Problem 59, Theorem 60, and Corollary 61 prove checked-reduction EP ($\vdash_{\mathrm{red}}$, hence also $\vdash_R$) under weak normalization of types together with an induction hypothesis on predecessors (Theorem 60), or under strong normalization of types of the **diagonal closure** (Definition 6, p. 778; Theorem 19 & Corollary 61). Proposition 48 and Open Question 49 (pp. 799–800) leave non-normalizing systems open.
   - **Verdict:** **Hypothesis mismatch (compatible).** Requires normalization of types (in fact of the diagonal closure for Corollary 61), which fails for $\lambda\star$.

10. **Francisco Gutiérrez and Blas C. Ruiz (2002–2003)**:
    - *Order Functional Pure Type Systems*, ENTCS 76 (2002), pp. 162–177, [doi:10.1016/S1571-0661(04)80792-8](https://doi.org/10.1016/S1571-0661%2804%2980792-8).
    - *A Cut-Free Sequent Calculus for Pure Type Systems Verifying the Structural Rules of Gentzen/Kleene*, LOPSTR 2002, LNCS 2664 (2003), pp. 17–31, [doi:10.1007/3-540-45013-0_2](https://doi.org/10.1007/3-540-45013-0_2).
    - *Cut Elimination in a Class of Sequent Calculi for Pure Type Systems*, ENTCS 84 (2003), pp. 105–116, [doi:10.1016/S1571-0661(04)80848-X](https://doi.org/10.1016/S1571-0661%2804%2980848-X).
    - *Expansion Postponement via Cut Elimination in Sequent Calculi for Pure Type Systems*, ICALP 2003, LNCS 2719 (2003), pp. 956–968, [doi:10.1007/3-540-45061-0_74](https://doi.org/10.1007/3-540-45061-0_74).
    - **Exact hypotheses & content:** Relates EP in natural-deduction PTSs to cut elimination in sequent calculi for PTSs (as cited on the TLCA 23 sheet and in Adams 2006, p. 240; Siles 2010, p. 36; Lengrand–Dyckhoff–McKinna 2011, p. 4). In ENTCS 84 (inspected in [sources/README.md](../sources/README.md#limits-of-related-results)), cut elimination is proved only under normalization and $\Pi$-independence (Theorem 5.2, p. 112). In ENTCS 76 §5, the projection to the functional kernel assumes a normalizing kernel. ICALP 2003 full text is paywalled on Springer; its abstract and citing papers confirm it establishes equivalences/implications between cut elimination and EP, not an unrestricted resolution.
    - **Verdict:** **Hypothesis mismatch / conditional equivalence (compatible; ICALP 2003 full text paywalled).** Notably, since Gutiérrez & Ruiz show EP is a necessary condition for their sequent cut elimination, a counterexample to traditional EP in $\lambda\star$ is also consistent with failure of cut elimination in that sequent formulation for $\lambda\star$, though we do not formally derive that corollary here.

11. **Robin Adams (2006; online 28 October 2005)**, *Pure type systems with judgemental equality*, Journal of Functional Programming 16(2), pp. 219–246; and **TLCA List of Open Problems, Problem #23** (sheet updated 4 February 2014).
    - **Stable links:** [doi:10.1017/S0956796805005770](https://doi.org/10.1017/S0956796805005770) ([Cambridge PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/43C76AF58785F4F6EC41F4D94FFE74C6/S0956796805005770a.pdf/div-class-title-pure-type-systems-with-judgemental-equality-div.pdf), SHA-256 `755d307065b9f3a99d394bbe280f35863e793b00d3290407442d5acdc45af6a8`); [TLCA 23 web page](https://tlca.di.unito.it/opltlca/opltlcasu30.html); [TLCA 23 PDF](https://tlca.di.unito.it/opltlca/problem23.pdf) (SHA-256 `4bdb5a073d77f511460c404a2efae21e61cebdc2ea1a2ce2d2ad07cd19ad383f`).
    - **Exact hypotheses & content:** Adams (2006) proves equivalence of external-conversion PTSs and judgemental-equality PTSs for functional PTSs (Theorems 4.5–4.6, pp. 237–238); on pp. 239–240 he explicitly treats expansion postponement as open ("Unfortunately, the properties of this relation prove difficult to establish. (See Gutiérrez & Ruiz (2003) for the latest progress on expansion postponement.)"). The TLCA 23 problem sheet asks "Does Expansion Postponement hold for every PTS?", but contains two bibliographic/typographic hazards documented in [paired-return-audit.md](../reviews/paired-return-audit.md) and [sources/README.md](../sources/README.md): (a) its printed `(expansion)` rule reverses the reduction arrow ($B \twoheadrightarrow_\beta A$) and checks the old type $\Gamma \vdash B : s$, making it redundant; (b) its prose states without qualification that Barthe proved EP for injective PTSs (and prints Barthe's year as 1998 rather than 1999), omitting that Barthe replaced the abstraction rule by $\vdash_{\mathrm{cl}}$.
    - **Verdict:** **Problem statement source (with printed-arrow and attribution discrepancies separated).**

12. **Vincent Siles (25 November 2010)**, *Investigation on the typing of equality in type systems*, PhD thesis, École Polytechnique; and **Vincent Siles and Hugo Herbelin (March 2012)**, *Pure Type System conversion is always typable*, Journal of Functional Programming 22(2), pp. 153–180.
    - **Stable links:** [Siles thesis PDF](https://www.lix.polytechnique.fr/~vsiles/papers/thesis.pdf) (SHA-256 `1a99aea53073794cf60e4c1a53e53f060b36a198ef62aaabc3b6d4f1cdd229da`); [doi:10.1017/S0956796812000044](https://doi.org/10.1017/S0956796812000044) ([Cambridge PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/0BFD4C10E4EBB7884E906982CD1B017F/S0956796812000044a.pdf/div-class-title-pure-type-system-conversion-is-always-typable-div.pdf), SHA-256 `36e7f74168e133133071311f31d1873e6dca17410f81efed57abf4e1dee69f35`).
    - **Checked locations:** Siles (2010), §2.2 (printed pp. 36–37, PDF pp. 44–45), §2.3–2.4 (printed pp. 45–54, PDF pp. 53–62), especially Figure 2.7 and Theorem 2.4.2 (printed p. 53, PDF p. 61). Siles & Herbelin (2012), checked in full (28 pp., pp. 153–180).
    - **Exact hypotheses & content:** Siles (2010, printed p. 37) explicitly writes that "the general question stays open," continuing in the next paragraph: "Unfortunately, we do not give an answer to this question, but a new approach and a new framework to the problem, which may lead to new ideas in this field." He proves **Theorem 2.4.2 (Expansion Postponement with delayed typing)** from ordinary natural deduction ($\Gamma \vdash M : T \Rightarrow \exists T'.\ T \twoheadrightarrow_\beta T' \land \Gamma \vdash_{d\,\mathrm{ep}} M : T'$) for a modified natural-deduction system (Figure 2.7) whose abstraction rule $\Pi r_d$ sorts $A : s_1$ and some $B' : s_2$ with $B' \twoheadrightarrow_\beta B$ instead of sorting $\Pi x:A.B$ directly, and explicitly explains (pp. 50–51, 54) that eliminating this delay fails at Pollack's abstraction premise. Siles & Herbelin (2012) settle Adams's judgemental-equality equivalence for **all** PTSs (`PTSe` $\Leftrightarrow$ `PTS`), not expansion postponement.
    - **Verdict:** **Rule mismatch (delayed abstraction) / different theorem (conversion typability).** Compatible with our counterexample; confirms the exact traditional-rule barrier remained open as of 2010–2012.

13. **Stéphane Lengrand, Roy Dyckhoff, and James McKinna (22 March 2011)**, *A Focused Sequent Calculus Framework for Proof-Search in Pure Type Systems*, Logical Methods in Computer Science 7(1:6), pp. 1–35.
    - **Stable link:** [doi:10.2168/LMCS-7(1:6)2011](https://doi.org/10.2168/LMCS-7%281%3A6%292011) ([LMCS PDF](https://lmcs.episciences.org/842/pdf), SHA-256 `90bd9dc6e02ff14207231d8287e400d5ad2a00bf405cb1020c2ecacb7f66dbb1`).
    - **Checked locations:** p. 4 and Theorem 5.2, p. 18.
    - **Exact hypotheses & content:** Theorem 5.2 proves soundness and completeness of the proof-search system `PS` (which omits type-checking) without invoking EP, explicitly remarking on p. 18: "neither part of the theorem relies on the unsolved problem of expansion postponement [vBJMP94, Pol98]."
    - **Verdict:** **Different system (no type-checking in `PS`); confirms EP remained open in 2011.**

14. **François Thiré (2019–2020)**, *Cumulative Types Systems and Levels* (LFMTP 2019 abstract) and *Interoperability between proof systems using the logical framework Dedukti* (PhD thesis, Université Paris-Saclay, 2020).
    - **Stable links:** [LFMTP 2019 abstract](https://github.com/LFMTP/lfmtp-page/blob/d4ad274bb94ed6191fc75b554d2e775a246e97b9/workshops/2019/inc/abstracts/thire.txt); [doi:10.70675/a0401fc4z9e58z488ez84bezd17c69085acb](https://doi.org/10.70675/a0401fc4z9e58z488ez84bezd17c69085acb) (HAL PDF gated by anti-bot challenge, not bypassed).
    - **Exact hypotheses & content:** The LFMTP 2019 abstract explicitly states that expansion postponement "is an open conjecture in the general case for PTS/CTS" and proves only conditional implications from a postulated well-founded level order on derivation trees.
    - **Verdict:** **Conditional / confirms open status as of 2019–2020 (full thesis PDF inaccessible due to HAL anti-bot gate).**

15. **OpenTCS problem entry** (*Expansion Postponement for Pure Type Systems*).
    - **Stable link:** [opentcs.cc/problems/expansion-postponement-for-pure-type-systems/](https://opentcs.cc/problems/expansion-postponement-for-pure-type-systems/) (checked 16 December 2026).
    - **Exact content:** Marked "Unverified" and explicitly states that its status follows the 21 July 2014 snapshot of Adams's TLCA page without independent updates since then.
    - **Verdict:** **Secondary tracker only; adds no post-2014 evidence.**

### 3. Recent 2025–2026 preprints and formalizations

16. **`jiamo/lambda-computability` (30 October 2026, Lean 4)**, commit `5474f4f3ff36b73d22cd96af8db49734374cc88d` (confirmed still default-branch HEAD on 16 December 2026).
    - **Stable link:** [M29-EP-NOTE.md](https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/docs/goal/evidence/M29-EP-NOTE.md); [Start/PTSExpansion.lean](https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/Start/PTSExpansion.lean); [Start/PTSExpansionLevels.lean](https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/Start/PTSExpansionLevels.lean); [docs/goal/evidence/M29-EP.md](https://github.com/jiamo/lambda-computability/blob/5474f4f3ff36b73d22cd96af8db49734374cc88d/docs/goal/evidence/M29-EP.md).
    - **Exact hypotheses & content:** Formalizes traditional $\vdash_R$ (`HasTypeR`) and EP (`ExpansionPostponement`). Proves EP and completeness of $\vdash_{\mathrm{sd}}$ for **stratified** PTSs without normalization (`expansionPostponement_of_stratification`), including non-normalizing stratified systems such as $\lambda U^-$ and a five-sort witness $W$. Explicitly proves `lambdaStar_not_stratified` (since $\star:\star$ violates $\ell(t)=\ell(s)+1$) and investigates a Hurkens-based candidate counterexample in $\lambda\star$ (`PTSHurkens.lean`, `M29-EP.md` lines 1890–1925), concluding that the apparent failure was a bounded search limit rather than a genuine counterexample. Also documents the missing step in Poll's Lemma 10.
    - **Verdict:** **Hypothesis mismatch (stratified PTSs only) and no counterexample found.** Compatible with our refutation in unstratified $\lambda\star$.

17. **OpenAI (25 September 2026)**, *Weak and strong normalization in pure type systems*, and **Francisco R. Villatoro (December 2026)**, *Strong normalization for the K-extension of arbitrary pure type systems* (2 December 2026) and *Variable-headed continuations in cut-free sequent calculi for pure type systems* (1 December 2026).
    - **Stable links:** [OpenAI preprint](https://github.com/openai/math/tree/main/preprints/Weak-and-strong-normalization-in-pure-type-systems-September-25-2026); [Villatoro K-extension (`2612.00215v1`)](https://hexagonmath.org/pdf/2612.00215v1) (returned HTTP 500 on 16 Dec 2026; previously verified 13 Dec 2026, SHA-256 `2cffecf8043a2ac64de72114584c3a7d0c0f4612c13aa7bf27eb30e877550404`, and Lean artifact [doi:10.5281/zenodo.24658978](https://doi.org/10.5281/zenodo.24658978)); [Villatoro continuations (`2612.00120v1`)](https://hexagonmath.org/pdf/2612.00120v1) (SHA-256 `d73ba4bac0e17d38210b0badba5f39ca885436a9cfc2741bc9e6cc11ba6907df`; Lean artifact [doi:10.5281/zenodo.24662300](https://doi.org/10.5281/zenodo.24662300)).
    - **Exact hypotheses & content:** The first two require system-wide weak normalization (`WN` of all legal expressions) to derive strong normalization (`SN`) of the system or its binary K-extension (used in [C017](../research/claims/C017.md) for a verified route to weakly normalizing EP). The third assumes cut-free sequent derivations on both sides or weak cut elimination.
    - **Verdict:** **Hypothesis mismatch (compatible).** None applies to non-normalizing $\lambda\star$ without cut-free assumptions.

18. **Pavel Sokolov and Alexander Kuklev (18 October 2026)**, *A sound pure type system with ranks as sorts and Type-in-Type*, [arXiv:2610.25085](https://arxiv.org/abs/2610.25085); and **Mario Carneiro, Thierry Coquand, and A. Mathieu (July / December 2026)**, *Definitional Inversion, without Normalisation*, [arXiv:2607.13662v2](https://arxiv.org/abs/2607.13662).
    - **Exact hypotheses & content:** Sokolov & Kuklev study strong normalization of a ranked PTS (`PTS-rk`) with a domain-sorting abstraction rule (checked in [sources/README.md](../sources/README.md#product-ranks-and-normal-types)). Carneiro, Coquand, and Mathieu prove definitional injectivity and no-confusion via domain-theoretic semantics without normalization, including for `Type : Type`, but do not address expansion postponement or reduction-only typing.
    - **Verdict:** **Different question / different rules (compatible).**

### 4. Earlier examples in the one-sort system $\lambda\star$ ($\star:\star$, $(\star,\star,\star)$)

Because our counterexample lives in $\lambda\star$, we specifically checked classic and recent constructions in $\lambda\star$ (and $\lambda U^-$ / $\lambda U$, which embed into $\lambda\star$ by collapsing sorts):

- **Girard's paradox and undecidability / non-termination in $\lambda\star$:** Jean-Yves Girard (1972) proved inconsistency of $\lambda U$ (and hence Martin-Löf's 1971 `Type : Type` calculus $\lambda\star$). Albert R. Meyer and Mark B. Reinhold (POPL 1986, pp. 287–295, [doi:10.1145/512644.512671](https://doi.org/10.1145/512644.512671)) proved that $\lambda\star$ admits fixed-point / looping combinators and undecidable typechecking; Thierry Coquand (LICS 1986; 1994) and Douglas J. Howe (LICS 1987) analyzed the paradox and its computational divergence. None of these addresses expansion postponement.
- **Antonius J. C. Hurkens (1995)**, *A Simplification of Girard's Paradox*, TLCA 1995, LNCS 902, pp. 266–278, [doi:10.1007/BFb0014058](https://doi.org/10.1007/BFb0014058) ([scan PDF](https://www.cs.cmu.edu/~kw/scans/hurkens95tlca.pdf), SHA-256 `0d2ec4b81578f6533ff9a14fd26ab0cf8dc3500ad25f59ea3adca08676ccc0c2`). Supplies the compact paradoxical universe $U,\tau,\sigma,\Delta,\Omega$ in $\lambda U^-$ (p. 269) that underlies the paired-return construction. Concerns logical inconsistency / non-normalization, not EP.
- **Gilles Barthe and Thierry Coquand (2006; online 16 September 2003)**, *Remarks on the equational theory of non-normalizing pure type systems*, JFP 16(2), pp. 137–155, [doi:10.1017/S0956796803004726](https://doi.org/10.1017/S0956796803004726) ([Cambridge PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7802BAE4C650D853790158D63E0CC4FE/S0956796803004726a.pdf/div-class-title-remarks-on-the-equational-theory-of-non-normalizing-pure-type-systems-div.pdf), SHA-256 `fe7f7dfb31d81efd526fd5e6f18ea203500db0047494e6164c354994d248835d`). Adapts Hurkens's paradox via Meyer & Reinhold's transformation into an annotated looping combinator $Y_H$ in $\lambda U^-$ (Definition 14, Theorem 15, Figure 3, pp. 146–147) and transfers it to $\lambda\star$ (Proposition 16, pp. 147–148) to refute **Preservation of Equational Theory (PET)** between domain-full and domain-free PTSs (Theorem 17, p. 148). This indexed loop is the direct structural ancestor of [C018](../research/claims/C018.md) and the paired-return witness, but Barthe & Coquand study domain-erasure equational theory rather than expansion postponement.
- **Herman Geuvers and Joep Verkoelen (13 February 2015; TYPES 2025)**, *The non-typability of some fixed-point combinators in Pure Type Systems*, [YCOMB.pdf](https://www.cs.ru.nl/~herman/PUBS/YCOMB.pdf) (SHA-256 `10f17a1bea1db999e3578064e0ddab984f911a8b1569add4f60c56f26ad0185b`) and [TYPES 2025 abstract](https://msp-strath.github.io/MSPweb/types2025/abstracts/TYPES2025_paper58.pdf). Analyzes growing annotations in Hurkens-style indexed loops vs. true fixed-point combinators in $\lambda U$ (Definition 2.1, Corollary 3.3, §4, pp. 2, 12–13). Does not study $\vdash_R$ or EP.
- **Repository precursor [C018](../research/claims/C018.md) and `jiamo` (2026) Hurkens test.** Both use Hurkens-derived loops inside $\lambda\star$ specifically in connection with EP. In C018, the closed term **already has a direct $\vdash_R$ typing**, showing that an infinite loop of possible returns alone does not defeat EP. In `jiamo`'s `M29-EP.md` (lines 1890–1925), the tested Hurkens term also turned out to have a valid $\vdash_R$ typing missed by a bounded search. What the paired-return construction adds is the two-column pairing of computing programs $(C,H)$ with declared variables $(d:C^\top, l:H^\top)$ so that **every** $\vdash_R$ assignment of **every** reduct is forced to descend strictly through the product-formation premise of abstraction.

---

## Search log and coverage limits

All searches below were executed on **16 December 2026** (supplementing the 13 December 2026 checks recorded in [sources/README.md](../sources/README.md)):

| Channel | Queries / scope | Results summary |
| --- | --- | --- |
| **Web search** | `"expansion postponement" "pure type systems" counterexample OR refuted OR fails OR false`; `"expansion postponement" "pure type systems" "Type : Type" OR "lambda-star" OR "non-normalizing" OR "non-normalising"`; `"Song Fangmin" "The expansion postponement in Pure Type Systems" JCST 1997`; `"Expansion Postponement" "Ruiz" OR "Gutierrez" OR "Siles" OR "Barthe" OR "Pollack" "Pure Type Systems"`; `"Expansion Postponement" "Siles" "Herbelin" OR "LMCS" OR "2012" OR "pure type systems"`; `"Expansion Postponement" "TLCA" "Problem 23" OR "opltlca" OR "opentcs" 2024 OR 2025 OR 2026`; `"Expansion Postponement" "pure type systems" site:arxiv.org OR site:hal.science OR site:github.com`; `"weak subject reduction" "pure type systems" "counterexample" OR "fails" OR "Pollack" OR "Poll"`; `"Expansion Postponement" "Pure Type Systems" ("thesis" OR "dissertation" OR "PhD")` | Returned classical literature (Pollack 1992/1994, Poll 1998, Barthe 1999, Gutiérrez–Ruiz 2003, Siles 2010, Adams TLCA 23), no counterexample to unrestricted traditional-rule EP. |
| **OpenAlex API** | Keyword search `"expansion postponement"` (76 works returned); forward-citation traces for Poll 1998 (14 citing works), Barthe 1999 (17 citing works), Song 1997 (2 citing works: Siles 2010, Thiré 2020), Gutiérrez–Ruiz ICALP 2003 (4 citing works), van Benthem Jutting–McKinna–Pollack 1994 (49 citing works, top 20 inspected), BHS 2001 (3 citing works), Adams 2006 (48 citing works, top 20 inspected), Siles–Herbelin 2012 (43 citing works, top 20 inspected). | Identified all major follow-ups including Lengrand–Dyckhoff–McKinna 2011, Thiré 2019/2020, Sokolov–Kuklev 2026, Carneiro–Coquand–Mathieu 2026. None settles traditional EP for arbitrary PTSs. |
| **arXiv API** | `all:"expansion postponement"` | 0 matches; also checked `arXiv:2607.13662v2` directly. |
| **Crossref API** | Verified DOI metadata for 18 primary publications (Barendregt 1991, Geuvers–Nederhof 1991, van Benthem Jutting 1993, vBJ–McKinna–Pollack 1994, Hurkens 1995, Song 1997, Poll 1998, Severi 1998, Barthe 1999, BHS 2001, Gutiérrez–Ruiz 2002/2003 × 4, Adams 2006, Barthe–Coquand 2006, Lengrand–Dyckhoff–McKinna 2011, Siles–Herbelin 2012, Meyer–Reinhold 1986). | Confirmed exact years, volumes, issues, page ranges, and DOIs (correcting TLCA 23's 1998 date for Barthe 1999). |
| **GitHub code & repo search** | `gh search code "expansion postponement"`; `gh search repos "expansion postponement"`; `gh search code "ExpansionPostponement"`; checked `jiamo/lambda-computability` commit history via GitHub API. | Only this repository and `jiamo/lambda-computability` (unchanged since 30 Oct 2026, `5474f4f`) contain formalizations of PTS expansion postponement. (Unrelated hit `zmli6/NewSP` uses "expansion postponement" for search-process operations.) |
| **Primary PDF / PS inspection** | Directly downloaded to a temporary directory outside the repo and inspected `proc92.ps.gz` (Pollack 1992), `lego1994.pdf` (Pollack 1994), `poll1998.pdf` & `poll1998_jfp.pdf` (Poll 1998), `barthe1999.pdf` (Barthe 1999), `tlca23.pdf` (Adams 2014), `adams2006.pdf` (Adams 2006), `siles2010.pdf` (Siles 2010), `lengrand2011_real.pdf` (LMCS 2011), `siles_herbelin2012.pdf` (JFP 2012), `hurkens1995.pdf`, `barthe_coquand2006.pdf`, `ycomb2015.pdf`, `villatoro_cont.pdf`, plus `LFMTP/lfmtp-page` Thiré 2019 abstract and `jiamo` `M29-EP-NOTE.md`. | Verified exact theorem numbers, rule displays, and quotations. |

### Inaccessible or gated items

The following sources were **not** inspected in full on 16 December 2026 (no paywalls or anti-bot gates were bypassed):
- **Song (1997)**, JCST 12(6):555–563 — paywalled on Springer; `jcst.ict.ac.cn` presented a CAPTCHA page. Checked via Springer abstract, Crossref metadata, and Siles (2010, printed p. 36).
- **van Benthem Jutting, McKinna, Pollack (1994)**, LNCS 806:19–61 — paywalled on Springer. Checked via Springer abstract, Crossref metadata, and detailed citations in Pollack (1994), Poll (1998), and Barthe (1999).
- **Severi (1998)**, Inf. & Comp. 143(1):1–23 — paywalled on Elsevier. Checked via Crossref metadata and Barthe (1999, §6.2, p. 693).
- **Ruiz Jiménez (2000)**, WFLP 2000:210–224 & APPIA-GULP-PRODE 2000 — proceedings full text unavailable online. Checked via DBLP, conference abstract, and Adams (2006, p. 239).
- **Gutiérrez & Ruiz (2003)**, ICALP 2003 LNCS 2719:956–968 and LOPSTR 2002 LNCS 2664:17–31 — paywalled on Springer. Checked via Springer abstracts, Crossref metadata, ENTCS 84 (earlier inspected), Adams (2006, p. 240), Siles (2010), and Lengrand–Dyckhoff–McKinna (2011).
- **Barthe, Hatcliff, Sørensen (2001)**, TCS 266:773–818 — ScienceDirect full text not re-downloaded on 16 December 2026; exact theorem/definition numbers (`Definition 6`, `Theorem 19`, `Proposition 48`, `Open Question 49`, `Problem 59`, `Theorem 60`, `Corollary 61`) were verified earlier in [sources/README.md](../sources/README.md#limits-of-related-results) and Crossref metadata re-verified on 16 December 2026.
- **Thiré (2020)**, PhD thesis (`tel-03224039`) — `hal.science` presented an anti-bot challenge. Checked via OpenAlex metadata and the open LFMTP 2019 abstract.
- **Villatoro (2 December 2026)**, `2612.00215v1` — `hexagonmath.org` returned HTTP 500 on 16 December 2026; previously verified in full on 13 December 2026 in [sources/README.md](../sources/README.md#binary-marks-and-the-normalizing-case) with SHA-256 `2cffecf8043a2ac64de72114584c3a7d0c0f4612c13aa7bf27eb30e877550404` and Zenodo archive `10.5281/zenodo.24658978`.
- **Unindexed / non-English / unpublished manuscripts**, mailing-list posts (e.g., TYPES-list archives not surfaced by the queries above), and private formalizations cannot be ruled out by any bounded search.

---

## Verified bibliography entries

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
```

---

## Proposed related-work paragraph (for `paper/paired-return.tex`)

> Expansion postponement for pure type systems was raised by Barendregt and formulated explicitly by Pollack \cite{pollack92,pollack94} (Conjecture~3.1 and Definition~4.11; see also \cite{vbjmp}) and Poll \cite{poll} (Open Problem~5), and later recorded as TLCA Open Problem~23 \cite{adams}. Pollack showed that postponement for the reduction-only systems $\vdash_{\mathrm{RED}}$ and $\vdash_{\mathrm{red}}$ is equivalent to weak subject reduction \cite[pp.~89--90, Definition~4.11 and Lemma~4.12]{pollack94} and gave an example in the Calculus of Constructions refuting \emph{exact} subject reduction for both $\vdash_{\mathrm{red}}$ and $\vdash_{\mathrm{RED}}$ \cite[pp.~88--89, Example~4.10]{pollack94}, while retracting an early functional-PTS proof \cite[p.~271]{pollack92}. Positive results fall into two families, both compatible with our counterexample in the non-normalizing, unstratified one-sort system $\lambda\star$. First, under normalization or stratification hypotheses, Poll \cite{poll} treated systems with normalizing types (though Corollary~13 prints the reversed reduction arrow and Lemma~10 omits a substitution step at abstraction), Barthe, Hatcliff, and S{\o}rensen \cite{bhs} proved checked-reduction postponement under strong normalization of types of the diagonal closure, Guti{\'e}rrez and Ruiz \cite{gr-entcs,gr-icalp} linked postponement to cut elimination in sequent calculi (proving the latter under normalization and $\Pi$-independence), and a Lean development \cite{jiamo} establishes postponement for stratified specifications without normalization. Second, several authors proved postponement or syntax-directed completeness only after replacing the traditional product-sorting premise of abstraction: Pollack's semi-full presentation \cite{pollack92,pollack94}, Barthe's classification-based system $\vdash_{\mathrm{cl}}$ and its reduction-only variant $\vdash_{\mathrm{ep}}$ for injective specifications \cite{barthe} (which explicitly includes $\lambda\star$, pp.~690, 695), and Siles's delayed-typing system \cite[Theorem~2.4.2]{siles}. Our witness in $\lambda\star$---a finite, functional, injective, persistent, and full specification---shows concretely that none of those structural specification restrictions suffices under the traditional abstraction rule, and that Barthe's classification-based result cannot be transferred back to the traditional rules. Structurally, the witness adapts the indexed Hurkens loop of Barthe and Coquand \cite{hurkens,bc}, which they used to refute preservation of equational theory under domain erasure in $\lambda U^-$ and $\lambda\star$. In the sources consulted (noting that full texts of \cite{song}, \cite{gr-icalp}, and certain theses were not accessible), we found no prior counterexample to historical expansion postponement under the traditional abstraction rule; we make no claim of first discovery.

---

## Recommendations for `#145` and remaining uncertainties

- **Attribution guidance for `#145`:**
  1. Credit Barendregt and Pollack (1992, 1994) for originating the conjecture, Poll (1998, Problem 5) for the canonical statement, and Adams (TLCA 23) for recording it (explicitly separating the printed arrow typo and the abbreviated Barthe attribution).
  2. Credit Hurkens (1995) and Barthe & Coquand (2006) for the paradoxical universe and Meyer–Reinhold annotated looping combinator in $\lambda U^-$ / $\lambda\star$.
  3. Explicitly note that $\lambda\star$ satisfies Barthe's definitions of functional, weakly injective, injective, persistent, full, semi-full, and M-injective (and Pollack's DTP), making the separation between Barthe's classification-based $\vdash_{\mathrm{ep}}$ and traditional $\vdash_R$ airtight.
  4. Avoid claiming "first counterexample" or "first solution"; instead state precisely what was checked and cite the search scope and inaccessible texts.
- **Remaining uncertainties:**
  - Exact necessary/sufficient conditions in Song (1997) and the full proof structure of Ruiz Jiménez (2000) and Gutiérrez & Ruiz (ICALP 2003) could not be read directly due to paywalls/CAPTCHA.
  - Whether any non-normalizing, non-injective, or non-full PTS with a strictly smaller counterexample exists, and whether the traditional-rule counterexample yields a direct refutation of cut elimination in Gutiérrez & Ruiz's sequent calculus for $\lambda\star$, remain outside the verified scope.

---

## Independent reader verification

On 16 December 2026, an independent read-only auditor checked every closest match, theorem/definition/figure number, page range, quotation, SHA-256 digest, local link, and bibliographic entry in the initial draft of this note against all 14 inspected primary PDF/PostScript files (including raw dvips PostScript coordinates in `proc92.ps.gz` and rendered PNG pages of `lego1994.pdf`, `poll1998.pdf`, `poll1998_jfp.pdf`, `barthe1999.pdf`, `tlca23.pdf`, and `hurkens1995.pdf`).

The auditor confirmed the core verdict (no prior proof or refutation of traditional-rule EP in the inspected sources; no contradiction with Poll 1998, Barthe 1999, BHS 2001, Gutiérrez–Ruiz 2003, Siles 2010, or `jiamo` 2026; defensible no-priority-claim wording) and caught the following issues, all fixed in this revision:

1. **Pollack (1992) $\mathrm{Sort}^T$ vs. $\mathrm{Sort}_T$:** Corrected `sf-lda`/`sdsf-lda` in the comparison table and source entry from $B \notin \mathrm{Sort}_T$ (typedsorts, Def. 4.3, p. 284) to $B \notin \mathrm{Sort}^T$ (topsorts, p. 283), verified by dvips glyph y-coordinates on pp. 283–284 and 286; separated `SFTS` (`sf-conv` + $\Gamma \vdash_{\mathrm{sf}} A : s$) from `SDSFTS` ($\Gamma \vdash_{\mathrm{sdsf}} A :_{\twoheadrightarrow} s$).
2. **Siles (2010) Theorem 2.4.2 and Figure 2.7:** Corrected the premise of Theorem 2.4.2 (printed p. 53 / PDF p. 61) from $\Gamma \vdash_d m : A$ (the sequent calculus Theorem 2.4.1 on printed p. 51) to ordinary natural deduction $\Gamma \vdash m : A$, and listed all five premises of Figure 2.7's delayed abstraction rule $\Pi r_d$.
3. **Notation disambiguation for $\vdash_R$:** Added an explicit disambiguation note separating this repository's unchecked $\vdash_R$ from Barthe/BHS's checked $\vdash_{\mathrm{red}}$ and used $\vdash_{\mathrm{red}}$ consistently for checked reduction throughout.
4. **Page ranges, dates, and exact attributions:** Corrected Pollack (1992) Table 5 (p. 276) and §4 (pp. 283–287), Pollack (1994) §4.7 (printed pp. 87–92, PDF pp. 98–103), Chapter 5 (printed pp. 93–129, §5.1 pp. 93–117), Example 4.10 (applies to both $\vdash_{\mathrm{red}}$ and $\vdash_{\mathrm{RED}}$, pp. 88–89), and Definition 4.11 + Lemma 4.12 (pp. 89–90); Poll (1998) author vs. JFP page pairs; Barthe (1999) Def. 2 (p. 677), Defs. 26–28 (pp. 690–691), Appendix (pp. 694–697), Fact 30 (p. 695), M-injective scaling remark (p. 697), and Figure 3's modified `(product)` rule; Adams (2006) Theorems 4.5–4.6 (pp. 237–238) and pp. 239–240; Siles (2010) p. 37 quotation accuracy; Siles & Herbelin (2012) page count (28 pp.); Lengrand–Dyckhoff–McKinna (2011) date (22 March 2011), page range (pp. 1–35), title hyphenation (`Proof-Search`), and BibTeX `number = {1:6}`; Barthe & Coquand (2006) Proposition 16 and Theorem 17 (pp. 147–148); and Villatoro `2612.00120v1` full title.
5. **Bibliography and related-work paragraph:** Added `\bibitem{jiamo}` and matching BibTeX entry, standardized sentence case in `\bibitem{pollack94}`, standardized spelling and LaTeX `---` dashes, and tightened BHS to "strong normalization of types of the diagonal closure."
