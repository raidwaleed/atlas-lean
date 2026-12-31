# Edge sides of uniform binary trees with only distant leaves

Let $n\ge3$, and let $T$ be uniformly distributed on the set of all unrooted binary trees with $n$ labelled leaves. A *side* of an edge $e$ is a pair $(e,u)$ of $e$ and one of its two endpoints $u$. For an integer $d\ge0$ let $X_d$ be the number of the sides $(e,u)$ of edges of $T$ such that, after $e$ is deleted, every leaf of $T$ in the part that contains $u$ has a distance of at least $d$ from $u$. Put $k=2^d+1$. If $k>n$, then $X_d=0$. If $k\le n$, then

$$
\mathbb E\,X_d=k\,(2n-3)\prod_{j=3}^{k}\frac{n-j+1}{2n-j}\le k\,(2n-3)\,2^{2-k} .
$$

An edge is counted twice if both of its sides have this property. For $d=0$ the product is empty, and $X_0=2(2n-3)$ is twice the number of edges.

## Depends on

- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)

## Proof depends on

- [The number of unrooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/nat-card-unrooted-binary-tree.md)
- [Counts in a labelled product](../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/symbolic-methods-and-marked-parameters/labelled-symbolic-method/labelled-product-count.md) and [exponential generating function for labelled sets of fixed cardinality](../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/symbolic-methods-and-marked-parameters/labelled-symbolic-method/labelled-set-fixed-size-egf.md), for the generating function of rooted binary trees
- [Lagrange–Bürmann formula from the fixed-point equation alone](../../../../RingTheory/formal-power-series/lagrange-inversion-theorem/fps-lagrange-burmann-coeff.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- P. L. Erdős, M. A. Steel, L. A. Székely and T. J. Warnow, "A few logs suffice to build (almost) all trees (I)", *Random Struct. Algorithms* 14 (1999), 153–184, <https://doi.org/10.1002/(sici)1098-2418(199903)14:2%3C153::aid-rsa3%3E3.0.co;2-r>, Theorem 10 (not read; unverified): background, for the depth of uniform random trees.
- The statement in this form and its proof are derived here.
