# Review of Where an odd return must go

13 December 2026 · [Issue 58 and public verification](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/58) · [Reading copy](../output/pdf/component.pdf) · [Editable LaTeX](../paper/component.tex) · [Proof review](component.md)

## What changed

This four-page working paper gives the component argument in [C041](../research/claims/C041.md). It cites three facts from [Closed walks in the product rules](../output/pdf/signed-rules.pdf), specifies the use of ordinary typing and keeps the new substitution induction separate. The two-sort example requires a real last expansion. In λ2 the restriction on replacing type variables fails. The necessary condition gives no counterexample in that case.

## Independent readings

A fresh reader checked the two directions against the problem sheet and Poll, reconstructed the passing example and confirmed the limit at λ₂. They objected to extending the substitution. In a source context z:b, x:z we could send z to a sort t with t:b. Then the image of x could have type t even though the old declaration z was a variable.

We revised pages 3–4 to make the source of each induction explicit. At a variable the source judgment already needs a sort. Generation would give z ≡ p, impossible for a variable and a sort. At a product the codomain induction uses Γ,x:A. Older source declarations cannot mention the new variable. If only Aσ becomes a sort, rigidity at x imposes no condition. The same reader rechecked the revision without opening Lean and withdrew the objection. They stressed that the parity and fixed point arguments remain dependencies of this companion paper. See [the earlier paper](../output/pdf/signed-rules.pdf), [its review](signed-paper.md) and [the detailed comparison](../research/claims/C036.md).

A separate reader compared the theorem, hypotheses, induction, examples and line references to the proof at fe440a7. They found no mismatch in the theorem. They corrected our explanation of [the chain bound](../formal/FrontierResearch/Interval.lean#L27-L41). It uses comparability and reversal of inclusion. Finiteness of argument lists enters later, when finding a dependency. We also clarified the choice of the bottom mark, the disjunction on page 1 and the example on page 4. We replaced an ambiguous lemma number with a pointer to the [missing argument proof](../formal/FrontierResearch/Barrier.lean#L26-L54). Neither reading supplies a general solution.

## Clean build and inspection

Built the new paper from a Git archive of [9557031](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/955703119ed60d642d122c24229c5f41ac8eab6a) with the old PDFs moved aside, using Python 3.12.5 and Tectonic 0.17.0. The [build command](../paper/compile.py) calls one compiler at a time with a fixed date and a 120-second limit.

```sh
python3.12 paper/compile.py component
```

The clean PDF matches the committed copy byte for byte. SHA-256 is `f9c2987ca84b1e9bda5ca5fb5efde3d1baf7e3a49323e1f716b05d2bf52a36a5`. The first ten sources, local style and builder are unchanged. Compared those ten PDFs to their [previous clean builds](publication.md) as well.

Inspected the four rendered pages, formulas, links, margins and running text. An early build omitted one math font’s Unicode map. Changing the substitution notation restored it. All 12 fonts now have Unicode maps and are embedded and subset. The 20 link rectangles stay inside the pages, including 16 checked Lean line ranges. All 15 distinct target files returned HTTP 200. Proof links use [fe440a7](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/fe440a7e568888fec08ebea57d200e12b8ccbe9e). The paper changes no proof. The [formal checks](component.md#clean-result) still apply.
