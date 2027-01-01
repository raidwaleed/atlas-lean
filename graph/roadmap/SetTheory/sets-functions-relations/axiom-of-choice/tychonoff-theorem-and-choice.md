# Kelley's theorem on Tychonoff's theorem and the axiom of choice in ZF

Work in Zermelo–Fraenkel set theory without the axiom of choice ([ZF](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zf-axioms.md)). A topological space is *compact* if every cover of it by open sets has a finite subcover; no separation axiom is assumed.

ZF proves the following implication: if for every family $(X_i)_{i \in I}$ of compact topological spaces, with an arbitrary index set $I$, the product $\prod_{i \in I} X_i$ with the [product topology](../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md) is compact, then the axiom of choice holds, that is, for every family $(A_i)_{i \in I}$ of nonempty sets there is a function $f$ on $I$ with $f(i) \in A_i$ for all $i \in I$.

## Expansion

Let $(A_i)_{i \in I}$ be a family of nonempty sets. Take one object $\infty$ that belongs to no $A_i$, for example the union of all $A_i$, by the axiom of foundation, and give $X_i = A_i \cup \{\infty\}$ the topology with the open sets $\emptyset$, $\{\infty\}$, $A_i$ and $X_i$. A space with finitely many open sets is compact, so by hypothesis the product $P = \prod_{i \in I} X_i$ is compact. For every $i \in I$ the set $F_i = \{f \in P : f(i) \in A_i\}$ is closed in $P$, because $A_i$ is closed in $X_i$. Any finitely many of the sets $F_i$ have a common element: choose an element of $A_i$ for these finitely many $i$, and take the value $\infty$ at all other indices. In a compact space, closed sets of which any finitely many have a common element all have a common element. So there is an $f$ that lies in all $F_i$, and this $f$ is the required function. Only finitely many elements are chosen in this argument, which ZF allows. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Kelley's article for the proof that Tychonoff's theorem implies the axiom of choice, compare the statement with it, in particular the topology on the factors, and give the place.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zf-axioms.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Product topology](../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Choice](../../axiomatic-set-theory/zermelo-fraenkel-axioms/choice.md)

## Proof depends on

- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [In ZF, the axiom of choice is equivalent to the existence of choice functions](choice-equivalences-proof/choice-iff-choice-functions.md)

## Related topics

- [Tychonoff's theorem](../../../Topology/compactness/tychonoff-theorem.md)

## Sources

- J. L. Kelley, "The Tychonoff product theorem implies the axiom of choice", *Fundamenta Mathematicae* 37 (1950), 75–76 (not read; unverified).
