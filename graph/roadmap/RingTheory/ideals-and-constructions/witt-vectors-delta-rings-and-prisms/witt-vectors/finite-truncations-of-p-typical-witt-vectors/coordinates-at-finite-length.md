# The coordinates of a finite Witt vector

Let $p$ be prime, let $n$ be a nonnegative integer and let $R$ be a commutative ring with identity. The underlying set of length-$n$ $p$-typical Witt vectors over $R$ is the set of functions

$$\{0,\ldots,n-1\}\longrightarrow R.$$

Thus its elements are tuples of $n$ Witt coordinates. For $n=0$ there is a single empty tuple. The set itself depends neither on $p$ nor on the ring structure of $R$; $p$ is a parameter for the arithmetic, not an additional coordinate.

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (2014), Example 2.3(ii) and Definition 2.4, p. 5, and Remark 2.8, p. 6, for the Witt coordinates indexed by prime powers, or equivalently by their exponents. These passages use a ring and nonempty index sets.
- Mathlib, revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`: [TruncatedWittVector](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/RingTheory/WittVector/Truncated.lean#L63 "TruncatedWittVector").
