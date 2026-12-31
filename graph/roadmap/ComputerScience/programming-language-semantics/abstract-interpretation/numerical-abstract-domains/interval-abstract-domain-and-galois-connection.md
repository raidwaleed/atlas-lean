# Interval abstract domain and Galois insertion

Let $T$ be a nonempty conditionally complete linear order with neither a least nor a greatest element, and let $V$ be a finite set of variables. Examples of $T$ are the integers and the reals. The interval abstract domain consists of a complete lattice of intervals, a Galois insertion from subsets of $T$ into this lattice, and a concretization map for boxes over $V$.

## Intervals

Adjoin two endpoints with $-\infty < t < +\infty$ for every $t\in T$. The elements of $\mathcal I(T)$ are a bottom element $\bot$ and intervals $[a,b]$ with $a\in T\cup\{-\infty\}$, $b\in T\cup\{+\infty\}$ and $a\le b$. The top element is $[-\infty,+\infty]$, and the order above $\bot$ is

$$
[a,b]\sqsubseteq[c,d]\quad\Longleftrightarrow\quad c\le a\ \text{ and }\ b\le d.
$$

Concretization sends $\bot$ to $\varnothing$ and $[a,b]$ to $\gamma([a,b])=\{t\in T\mid a\le t\le b\}$. Abstraction sends $\varnothing$ to $\bot$. For nonempty $S\subseteq T$, set $\alpha(S)=[\inf S,\sup S]$, taking the infimum in $T\cup\{-\infty\}$ and the supremum in $T\cup\{+\infty\}$. An unbounded side thus gives the corresponding infinite endpoint.

The [Galois connection](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md) and insertion laws are, for every $S\subseteq T$ and $I\in\mathcal I(T)$,

$$
\alpha(S)\sqsubseteq I\quad\Longleftrightarrow\quad S\subseteq\gamma(I),
\qquad \alpha(\gamma(I))=I.
$$

For $S$ with $\gamma(\alpha(S))\subseteq S$, the insertion chooses $\alpha(S)$ as the interval representing $S$. The [complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md) uses $\alpha$ on the union of the concretizations for a join and on their intersection for a meet. In particular, the empty family has join $\bot$ and meet $[-\infty,+\infty]$.

## Boxes

A box is either $\bot_V$ or a map $\rho:V\to\mathcal I(T)\setminus\{\bot\}$. Its concretization is

$$
\gamma_V(\bot_V)=\varnothing,\qquad
\gamma_V(\rho)=\{\sigma:V\to T\mid \forall v\in V,\ \sigma(v)\in\gamma(\rho(v))\}.
$$

In particular, when $V=\varnothing$, the empty map represents the singleton consisting of the empty assignment, not the empty set.

## Remarks

These calculations are separate from the definition. The join of two nonbottom intervals takes the smaller lower endpoint and the larger upper endpoint. Their meet takes the larger lower endpoint and the smaller upper endpoint, returning $\bot$ if the former exceeds the latter.

See the [increasing chain](../widening-narrowing-and-policy-iteration/unbounded-loop-divergent-kleene-chain-on-intervals.md) and [decreasing chain](descending-chain-of-integer-intervals.md) of integer intervals. Real intervals also have infinite height: as the natural number $n$ increases, $[0,n]$ strictly increases by the endpoint order. For the contrast with rational endpoints, see [a set of rationals with no least enclosing rational interval](rational-intervals-without-a-least-enclosure.md).

## Sources

- P. Cousot and R. Cousot, "Abstract interpretation: a unified lattice model for static analysis of programs by construction or approximation of fixpoints", *Proceedings of the 4th ACM POPL*, 1977, pp. 238–252, Section 7, <https://doi.org/10.1145/512950.512973>
- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, Section 4.2, <https://doi.org/10.1561/2500000034>
