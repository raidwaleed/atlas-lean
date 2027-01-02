# Two positive weights in the Veronese coefficient formula

Let $r\ge 1$ and $d\ge 0$ be integers. For a nonnegative integer $q$, write $C(r-1,d,q)$ for the number of ordered $d$-tuples of integers between $0$ and $r-1$ inclusive whose sum is $q$. For $d=0$ the empty tuple counts once at $q=0$ and not at any other sum.

For every integer $i$ with $0\le i\le d$, the diagonal weight satisfies

$$
C(r-1,d,ir-i)\ge 1.
$$

If $r\ge d$ and $1\le i<d$, the weight of the constant term also satisfies

$$
C(r-1,d,ir)\ge 1.
$$

The second range of indices is empty for $d=0$ and $d=1$.

## Depends on

- [Weak composition](../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/weak-composition.md), with each part at most $r-1$.
- [Cardinality of a finite set](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)

## Proof depends on

None beyond the definitions above.

## Sources

- Francesco Brenti and Volkmar Welker, [*The Veronese construction for formal power series and graded algebras*](https://arxiv.org/pdf/0712.2645v1), *Advances in Applied Mathematics* **42** (2009), 545–556. In arXiv:0712.2645v1, see §1, p. 2, for the tuple count, and the proof of Corollary 1.3, p. 3, for the two lower bounds.
