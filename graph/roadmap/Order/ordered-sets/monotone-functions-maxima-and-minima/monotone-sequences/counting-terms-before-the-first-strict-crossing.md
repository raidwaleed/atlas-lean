# Counting terms before the first strict crossing

Let $(s_n)_{n\ge 0}$ be a nondecreasing sequence of real numbers and let
$T\ge s_0$. Count indices, not distinct values, and omit the initial index:

$$
J_T=\{j\in\mathbb N:1\le j,\ s_j\le T\}.
$$

The following conditions are equivalent:

1. $J_T$ is finite.
2. Some term of the sequence is strictly greater than $T$.
3. There is a unique $n\in\mathbb N$ with $s_n\le T<s_{n+1}$.

Under these conditions $J_T=\{1,\ldots,n\}$ and $|J_T|=n$, with the
empty set when $n=0$. In particular, every positive index at which the
sequence equals $T$ is counted. The sequence need not be unbounded.

## Depends on

- [Monotone functions on preorders](../monotone-functions-on-preorders/monotone-functions-on-preorders.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)

## Proof depends on

- [Maximum of a nonempty finite set](../../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/max.md): if $J_T$ is nonempty and finite, the term after its largest index exceeds $T$.
- [Every nonempty set of natural numbers has a least element](../../preorders-partial-orders-and-bounds/well-ordering-naturals.md): choose the first index with $s_j>T$; it is positive since $s_0\le T$.
- [Cardinality of a left-open interval of natural numbers](../../../intervals-and-graded-orders/finitary-intervals/consecutive-enumeration-of-finite-natural-interv/cardinality-of-a-left-open-natural-interval.md): count the indices in $(0,n]$.

## Related results

- [Passage between a count and an epoch](../../../../Probability/point-processes/count-clt/count-lt-iff-lt-arrival-time.md): the renewal count comparison assumes that epochs tend to infinity.

## Expansion

Formalize the crossing at a single threshold without assigning a finite
count to an infinite set of indices. Include the case where $s_1>T$.

## Sources

Derived from monotonicity and the least-element property of the natural numbers.
