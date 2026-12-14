# Review of the cost of requiring every ordinary stop

14 December 2026 · [Issue 101](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/101) · [C072](../research/claims/C072.md) · [Proof 66ae0bc](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/66ae0bcad4e110bf0cf8c26499c973101f44e2f4)

An initial trial used λd:e.g e itself as argument to a checker in a bare product. Requiring the needed R typing of that argument would beg the question. Another proposal used a zero-argument stop. This would not witness the failure in a family satisfying the Q041 product test and starting with a product.

The successful proof uses the ordinarily sorted seven-node **application** as argument to h, not the lambda as an R argument. In fact [recover](../formal/FrontierResearch/BareStopTest.lean#L13-L39) works for an arbitrary reduct of an R-sorted term. The map weakens the original prefix by one. The declaration y supplies the use of the changed assignment. After inversion both new variables can be removed using the strengthening lemma for reducts of shifted terms. No unrestricted substitution is used in that direction. Check [the exact bare substitution](../formal/FrontierResearch/BareStop.lean#L48-L52) separately.

[Joint release evidence](seven-checks.md)

**Independent reconstruction.** A mathematical reader confirmed that application inversion rules out a typing of h U if the normal U cannot be typed and that the variable y still receives h U. They correctly distinguished the stop from a substituted subject. Their suggested positive example λf:e.h f would, however, have type Πf:e.e, whereas the needed type is Πf:e.h f. We reject that example. An exact argument is available by extending with a variable of the required bare product type. The proof uses the general substitution theorem directly. The product test itself remains a hypothesis about stops that can reach products.
