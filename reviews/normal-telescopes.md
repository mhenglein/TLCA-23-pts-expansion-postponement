# Review of the normal product criterion

14 December 2026 · [Issue 122](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122) · [C088](../research/claims/C088.md) · [A114](../research/approaches/A114.md)

## Independent proof checks

One reader reconstructed Section 1 independently, including the empty telescope and weakening over padding for an arbitrary length bound. The surviving m is a normal subject. The stronger conclusion about a sorted reduct requires a variable at the head of m with the specified product declaration. The diagnostic compared each application with the actual premises of the reduction-only rule. No substitution of mismatched arguments is made into an R derivation.

A second reader challenged the representation step. A representative of a product may be neutral even when its instance exposes a product. This motivated retaining independent formation premises in the enriched application rule. An earlier version asked only for conversion on specialization. At this reader’s suggestion the proof uses reductions, taking a fresh parameter for conversion. The reader checked the full text at SHA-256 `de91d96f6caaca018a55a35637ff1b45a17710e612953515b13dfe3af278708a`. They verified both directions, closure over fresh copies of the formal and local variables, the dummy binder, insertion of new parameters, the top-sort exception and reflection after extending Ω. Their suggested clarifications about closed actuals, weakening U and the two distinguished sorts are included. These are internal ordinary proof reviews.

## Scope and comparison

The [earlier proposals](../notes/parallel-readings.md) and [C071](../research/claims/C071.md) use related checker types. [C080](../research/claims/C080.md) allows a new body typing after a substitution. In [C085](../research/claims/C085.md) the product need only be cofinally sorted and have an initial R sort. In this construction the product is normal before the call. The reduction uses a fresh sort for the universal test and therefore does not eliminate either other case within every specification. No witness is known here. A failed induction or a nonnormalizing reduction sequence alone gives no negative judgment.
