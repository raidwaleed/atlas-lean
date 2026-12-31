# Allelic richness of a frequency vector

Let $n$ be a positive integer. At one locus, fix $n$ possible allele labels
$1,\ldots,n$. A population frequency vector $p$ assigns each label a real
number $p_i\ge 0$ with $\sum_{i=1}^n p_i=1$.

The **allelic richness** of $p$ is the number of labels present:

$$
A(p)=|S(p)|,\qquad S(p)=\{i\in\{1,\ldots,n\}:p_i>0\}.
$$

Each label counts once, however small its positive frequency. This is a
count in the population, not an expectation over samples.

## Depends on

- [Standard simplex](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md) for the domain of $A$.
- [Positive support](../../systems-biology/metabolic-networks/elementary-flux-modes/positive-support.md) for $S(p)$.
- [Cardinality of a finite set](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md) for the count.

## Proof depends on

None.

## Sources

This definition uses the population convention of the [four diversity comparisons](diversity-comparisons-with-600-gene-copies.md). Its two operations are `positiveSupport` in `Domains.Biology.Dynamics.EnzymeConstraints` and Mathlib's `Finset.card`.
