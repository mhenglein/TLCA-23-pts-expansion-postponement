# A repeated open computation

13 December 2026 · [Issue 53](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/53) · [Checked revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/4f98dcce18f90ccb09c865252471cb2b57e391ca) · [Statement and proof](../research/claims/C039.md)

## Independent readings

A mathematical reader started with the original question and reconstructed the argument in C039 before looking at any Lean file or other review. They recovered the same necessary product for the annotation, determinism, the restriction on the last argument of a replacement, and descent by strict size. In particular, recovering an ordinary sort for the annotation does not use uniqueness of types in the system. The last two weakenings are undone on a **syntactic equality**. The reader found no counterexample. They emphasized the need to lift through both products even when the second domain depends on the first variable.

A separate reader compared the definitions and proof to the sources at 4f98dcc. They confirmed the two lifts, the rewrite of the *endpoint* of the path in [recover](../formal/FrontierResearch/HeadFrame.lean#L156-L171), and the smaller induction bound in [rigid](../formal/FrontierResearch/HeadFrame.lean#L218-L243). No typing of the source or the substitution is required in [noOpenStep](../formal/FrontierResearch/HeadFrame.lean#L247-L262). They checked all three controls below and found no substantive discrepancy. Their request for a guide entry is addressed in [the Lean guide](../formal/README.md#open-head-computations).

The historical final step sorts the requested type by reductions alone and reduces that type to the inferred one. See [the two printings and Pollack's table](../sources/README.md#which-way-does-the-arrow-go). The obstruction uses ordinary typing and weak-head computation only. It does not prove a final step.

## The transport proposal

A separate mathematical attack pointed out the consequence of returning the original continuation before applying it to the identity. [returns](../formal/FrontierResearch/CastHead.lean#L40-L49) needs only the lambda's domain and an ordinary typing of the expression reducing to it. Ordinary subject reduction gives that lambda the assigned type. Product injectivity for conversion twice, followed by undoing a shift, gives X ≡ ★ → B. This argument does not use an injective specification.

Agreement of outputs alone gives no such comparison of function domains. For example take X = B = ★. The two constant functions on X → X and X → (★ → B) that return ★ give the same answer on their respective inputs. The two domains are inconvertible. There is even a map from the first input to the second given by i ↦ λh:X.λr:★.i h. Applied to the identity its answer at h and ★ reduces to h. Supplying this map to a continuation would change the required syntax. This observation concerns a proposed inference from outputs alone. It does not supply the equality proof or the closed family.

The [checked controls](../formal/FrontierResearch/CastHead.lean#L30-L93) are stronger tests of the actual proposal.

- Both open expressions have R typings. An instance with X = ★ → ★ exposes the product after three head steps.
- Allow a step inside a product and the repeated expression M(p) = ★ → p works. The earlier codomain G p is R-sorted. This does not force another visit.
- Omit the call of h and even M(p) = p works by head computation. A variable need not expose a product.

## Verification

At 4f98dcc with Python 3.12.5, Lean 4.33.1 and an unused output path outside the checkout, run

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output ../TLCA-23-replay-4f98dcc
```

PASS for the gate, infrastructure, formal check, 35 infrastructure tests, [804 exact axiom lists](../formal/audit.json) and fresh kernel replay of 116 modules. All 121 formal file hashes outside the guide matched the receipt. Of the 15 new audits, two use no axioms, two use only propext and eleven use propext and Quot.sound. The aggregate label INFRASTRUCTURE_ONLY describes the scope of these checks. Experiments NOT RUN. The certificate bounds check successful typings only.

[Q036](../research/questions/Q036.md) remains open for closed families. [Q037](../research/questions/Q037.md) isolates the case where the lambda body already applies its variable directly. No equivalence is claimed between either question and the [general substitution test](../research/claims/C029.md).
