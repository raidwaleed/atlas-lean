# Star discrepancy of the van der Corput sequence

Let $b\ge2$ and $n\ge1$ be integers. The first $n$ points $\phi_b(0),\phi_b(1),\ldots,\phi_b(n-1)$ of the [van der Corput sequence](radical-inverse-and-van-der-corput-sequence.md) in base $b$ have [star discrepancy](star-discrepancy.md) $D_n^*$ with

$$
nD_n^*\le\frac{\lfloor b/2\rfloor\log n}{\log b}+1+b.
$$

In particular, for a fixed base, $D_n^*=O(n^{-1}\log n)$ as $n\to\infty$. This is the case of dimension one of the bound for the [Halton sequence](halton-sequence-star-discrepancy.md).

## Depends on

- [Radical inverse and the van der Corput sequence](radical-inverse-and-van-der-corput-sequence.md)
- [Star discrepancy](star-discrepancy.md)
- [Natural-valued floor and ceiling](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)
- [Eventual domination by one constant](../../../asymptotic-analysis/big-o-along-a-filter/eventual-domination-by-one-constant.md)

## Proof depends on

- [Consecutive Halton points fill elementary boxes evenly](consecutive-halton-points-in-elementary-boxes.md)
- [Signed splitting of an anchored box](signed-splitting-of-an-anchored-box.md)
- [Nearest truncations in base b have digits of size at most b/2](nearest-truncations-give-signed-digits.md)
- [Halton sequence](halton-sequence.md): in dimension one the point with index $i$ is $\phi_b(i-1)$.
- [Counting Halton points in boxes aligned with the bases](halton-points-in-boxes-with-rational-corners.md): in dimension one an interval consisting of $q$ adjacent cells on a single grid has absolute count error at most $q$.
- [Last interval in the signed van der Corput splitting](last-interval-in-the-signed-van-der-corput-splitting.md)
- [The largest exponent whose power does not exceed the argument](../../../../NumberTheory/digits-numeration/numeration-automatic/the-floor-logarithm-on-natural-numbers/the-largest-exponent-whose-power-does-not-exceed.md)
- [Counting products of powers below a bound](counting-products-of-powers.md): with one base, the number of positive exponents $k$ with $b^k\le n$ is at most $\log n/\log b$.
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Expansion

Check the one-base estimate at the cited locator. Stop at the largest $a$ with $b^a\le n$. The first jump from zero to the nearest integer has zero count error. The next $a$ jumps are aligned intervals, and the last interval is covered using the grid one level finer. Keep the sign of each jump when forming the sum, then take absolute values.

## Sources

- H. Faure, P. Kritzer and F. Pillichshammer, From van der Corput to modern constructions of sequences for quasi-Monte Carlo rules, *Indagationes Mathematicae* 26 (2015), 760–822, author version <https://arxiv.org/abs/1506.03764v1>: §4.2, Theorem 48, p. 52, for one base (not read; unverified).
- The bound is derived here.
