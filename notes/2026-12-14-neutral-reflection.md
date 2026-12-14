# A stronger restriction on permanent loss

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/124) · [Proof revision](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/5fdf64651b03199f7e174e53159b12d35cb652d7) · [Review and reproduction](../reviews/neutral-reflection.md)

Take a term that can reduce to an application f a. Suppose f and a can each reach a normal form. Their application might run forever. The [C018](../research/claims/C018.md) seed is a checked example.

**Assume Six.** At any round k witnessing permanent loss for a [C104](../research/claims/C104.md) Long test, there is **one fixed local declaration** with the following property. Specialize the closed parameters, keep the earlier locals as variables and take k complete developments of that declaration. From then on it can never reach a normal form or even an application of two separately normalizable terms. The index of this declaration works for every further reduction. We do not assert that the declaration itself has lost its sort.

We also give a restriction on a single closed failed declaration and extend the [C103](../research/claims/C103.md) typing theorem to some contexts with no normal form. Historical expansion postponement (EP) and Six both remain open.

## Definitions

Use [ordinary typing D and reduction-only typing R](../research/problem.md). Include annotations and bodies under binders in reduction. Say A is **lost** if no reduct, even A itself, has any R sort. A **shallow** term is normal or an application of two normal terms. A term reaches a shallow term exactly when it can reach a normal form or an application of two separately weakly normalizing terms. In the second case normalize the operands separately, without contracting at the root.

Except for the raw reflection result, take e:e and both product rules (p,e,e) and (e,p,e) for every p. Fix any natural lower bound on local length. Six is the assertion of R sort e at round six on **all** eligible [C100](../research/claims/C100.md) samples at this bound. We use its equivalent closed formulation. For any normal R-valid telescope Z, normal Z ⊢R E:e and closed supply σ, Eσ has a reduct of some R sort. Actuals are normal and have R assignments convertible to the corresponding specialized declarations. These assignments can be reducible.

## Building a context

[Generated](../supplements/neutral-reflection/NeutralExtend.lean#L109-L115) in Γ means the following.

1. Pick a normal Y with Γ ⊢D Y:s for some s. Add a fresh z:Y.
2. Take z q₁ … qₙ, allowing zero arguments. Starting with Y, at each application follow weak-head reduction to the first product Πx:X.B. Require the next argument q to be normal with ordinary type X in Γ,z:Y. Continue with B[q/x]. An argument may mention z.
3. Require **A ↠ T** in Γ,z:Y, where T is the last return and A is weakened from Γ. Mere convertibility does not give this direction.

[Built](../supplements/neutral-reflection/NeutralExtend.lean#L142-L164) starts with the empty context and adds any declaration that has an R sort and is Generated in its preceding context. Every R-valid context with weakly normalizing declarations qualifies. Use a normal form of each declaration for Y, with zero arguments. The following strict inclusion needs no Six assumption.

### The loop control

In ★, [the C018 seed](../supplements/neutral-reflection/NeutralLoop.lean) has R sort ★. Develop its left operand 13 times and its right operand three times. The resulting operands are normal and the left has the shape λx:X.Πy:Y.Z. The Lean kernel computes the Boolean check by reflexivity. A separate structural proof gives normality from the check. Ordinary generation gives a sorted normal Πx:X.Πy:Y.Z and the right operand at X. Use this product as the fresh declaration and supply the right operand. The seed reduces to the return by contracting the exposed call.

The seed has **no normal form**. Otherwise the C018 exposure theorem applied at its putative normal form would force a strictly smaller normal subterm with the same live property. Structural descent in the size of the term is impossible. Thus the one-declaration context containing the seed is Built and fails weak normalization. This example separates the two hypotheses. It supplies no lost term.

## Why the substitution reflects typing

[Reflection](../supplements/neutral-reflection/NeutralReflect.lean) works in any pure type system. Map Γ into Δ by σ. Assume each image is normal and is not a lambda. Some raw τ must satisfy (σ i)τ ↠ i for every index. Finally every R assignment of an image must lie below its substituted source lookup. This includes proof of the lookup and must hold after any insertion of variables preserving and reflecting lookups on the image. The decoder τ needs no typing.

If Γ is R-valid and Δ ⊢R mσ:U, then **U = Tσ** for some Γ ⊢R m:T. No normality of m is needed. The proof lifts reductions of mσ to reductions of m, using passivity of the images. The decoder reflects conversion and the shapes of products and sorts. Induct on the R derivation with an extra insertion for weakening. At application pull back both assignments, join the convertible domains and leave the codomain unchanged. At abstraction first recover the body assignment as syntax. Repeat induction on the product proof with this precise codomain. Its domain sorting supplies validity for the deferred body derivation. The result also reflects a sorted reduct and cofinal sorting.

A [cover](../supplements/neutral-reflection/NeutralCover.lean) gives this map back, an ordinary typed substitution forward and an R-valid target with weakly normalizing declarations. Start with the empty cover. For a Built extension map the new variable to the fresh call above, after substituting older variables. Its arguments remain normal. Weak-head paths persist under substitution. The [C103 spine theorem](../formal/FrontierResearch/PrincipalSupplySpine.lean) supplies the R assignment in the target. Every assignment reduces from its principal return by head factorization, also under insertions. Decode the fresh head by a constant function that discards all its arguments and returns the original variable. This works even when the head occurs in its arguments. Ordinary conversion gives the forward map. This proves [extension](../supplements/neutral-reflection/NeutralExtend.lean#L116-L140) under Six.

## From a normal call to a declaration

Every [specialization](../supplements/neutral-reflection/NeutralSupply.lean) of a normal R-sorted E over a normal telescope, with a possibly open supply, is Generated. Use the normal fresh declaration ΠZ.e → E and supply the actuals followed by e. The sort of E can be arbitrary. Generation is closed under expansion. It also follows an exposed first product at a normal ordinarily typed argument when the starting type is ordinarily sorted. If the witness already returned a reduct, head factorization puts its first product below the original first product. Continue the call there.

Under Six in a covered context, a Generated type has a reduct of some R sort. Add the normal fresh declaration, apply the spine theorem transferred through the cover, then remove the fresh variable from the sorting of the reduct. This gives closed specialization with open actuals in Built contexts.

[The application step](../supplements/neutral-reflection/NeutralApplication.lean) handles a further difficulty. A normal generic m:T may become a type only after specialization, with Tσ convertible to a sort s. Suppose T is normal and R-sorted. Supply a new parameter of type T → e with

    λz:s.Πu:e.z .

Ordinary reduction of the sorting of Tσ gives the necessary axiom for s. The generic application to m is normal of sort e. Its instance exposes Πu:e.mσ by a single head contraction. Follow this product at e. The return is exactly mσ.

For Γ ⊢D f a:s with both operands normal, use [C088](../research/claims/C088.md) to represent the ordinary product assignment of f in a normal telescope. Add f and a as **separate** normal actuals, taking their matching R assignments by reflection and C103. Apply the previous step to the two new variables applied to each other. The generic assignment is normal because substituting a variable preserves normality. The resulting declaration is Generated. The application itself also has the exact R sort by joining the operand assignments. Consequently any ordinarily sorted term reaching a shallow term is Generated and has a reduct with its original R sort that is itself Generated.

## Exact tests and restrictions

Each of the following is [equivalent to Six](../supplements/neutral-reflection/NeutralFinal.lean).

* In a Built context every ordinary typing of an application tree with normal leaves at a normal assignment is an R typing at that assignment.
* The same holds in every context with shallow declarations. Ordinary validity suffices. Recover each declaration's R sort and generation in prefix order.
* Every normal R-sorted expression in a normal telescope has a reduct with some R sort after any supply into any Built context. Here the reduct is taken **after** substitution.

For the first two, forward induction on a tree only needs matching assignments up to conversion at intermediate nodes. Join the domains at each application and reduce to the requested normal assignment at the end. For the converse use the empty context, a single normal leaf and requested sort e in C103. The third converse restricts the target to the empty context and the initial sort to e.

**At the same round.** [NeutralLoss](../supplements/neutral-reflection/NeutralLoss.lean) takes any normal telescope Z and closed supply σ, with Z ⊢R ΠΔ.seven:e and at least two locals. The tail is k′ (λd:e.g e) at the last two variables g,k′. Suppose the C092 test is lost at round k. Its kth development reduces to the kth development of the specialized product by monotonicity of complete development. Development distributes over products and the tail stays normal. If every specialized domain after k developments reached a shallow term, recover each at its original sort in order, enter it as a Built declaration and narrow the next ordinary body. Recover the tail and rebuild the product with the original rules. This contradicts loss. Hence a fixed domain fails the reachability test. No later reduct can restore it. This proves the stated restriction for Long tests as a special case.

**One closed declaration.** Under Six, historical EP fails universally iff [Boundary](../supplements/neutral-reflection/NeutralBoundary.lean) holds in Ω⁺. Separately, EP in ★ fails iff Boundary holds in ★. It requires one triple W,I,J with all of the following.

* W and I have R sort e in the empty context, I → J in one step and W ↠ e → J, with the arrow an unused binder.
* In g:W the normal λd:e.g e has no R typing at all.
* Neither W nor J has any reduct that is Generated or reaches a shallow term. J is lost.
* For **every** W ↠ Πx:A.B we have A ↠ e. This product and B[e/x] are lost. No reduct of B[e/x] is Generated or reaches a shallow term.

For necessity start with [ShortContext](../supplements/persistent-sorting/ShortContext.lean#L278). If W were Generated, its singleton context would be Built and the ordinary typing of the normal lambda would give an R typing. Each exposed domain reduces to e by product compatibility. A sorted reduct of B[e/x] would type the lambda by reducing the assignment of g e. A sorted reduct of the product would give such a return by the neutral substitution theorem at the literal e. The open specialization and application steps give the exclusions. Conversely the failed lambda has an ordinary typing. EP would supply an R typing. The initial W has an R sort. We claim no preservation of that sort under arbitrary reductions.

## What remains

C088 gives a normal representative whose instance **reduces to** an arbitrary ordinary type. To use a fresh call we need its return **reachable from** the declaration. Reversing the first reduction is invalid. The next question is whether a closed failed declaration as above can always be represented in the required direction, or whether one can exhibit a triple and prove its negative typing property. These conclusions do not use an assumption that any failed triple exists.
