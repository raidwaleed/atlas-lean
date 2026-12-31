# A set of rationals with no least enclosing rational interval

Order the following subsets of $\mathbb Q$ by inclusion: the empty set and the closed intervals

$$
[a,b]_{\mathbb Q}=\{q\in\mathbb Q\mid a\le q\le b\},\qquad
a\in\mathbb Q\cup\{-\infty\},\quad b\in\mathbb Q\cup\{+\infty\},\quad a\le b.
$$

The set $S=\{q\in\mathbb Q\mid q^2 < 2\}$ has no least enclosing interval in this order. Equivalently, the family of singleton intervals $[q,q]_{\mathbb Q}$ for $q\in S$ has no supremum here. Thus these intervals do not form a complete lattice.

Compare the [interval abstract domain and Galois insertion](interval-abstract-domain-and-galois-connection.md). For soundness without an abstraction map, see [concretization-only soundness](../foundations-and-reduced-products/concretization-only-abstract-interpretation-soundness.md).

## Depends on

- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)

## Proof depends on

- [The square root of 2 is irrational](../../../../NumberTheory/diophantine-approximation/transcendence-irrationality/sqrt-two-irrational.md)
- [Rational density in an Archimedean ordered field](../../../../SetTheory/number-systems/archimedean-property-of-the-real-line/rational-density.md)

## Sources

- P. Cousot and R. Cousot, "Abstract interpretation: a unified lattice model for static analysis of programs by construction or approximation of fixpoints", *Proceedings of the 4th ACM POPL*, 1977, pp. 238–252, Section 7, <https://doi.org/10.1145/512950.512973>
- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, Section 4.2, <https://doi.org/10.1561/2500000034>
