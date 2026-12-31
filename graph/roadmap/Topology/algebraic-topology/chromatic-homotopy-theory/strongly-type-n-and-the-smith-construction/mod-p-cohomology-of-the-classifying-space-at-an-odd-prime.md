# Mod $p$ cohomology ring of a classifying space of $\mathbb Z/(p)$ at an odd prime

Let $p$ be an odd prime and let $B$ be an [Eilenberg–MacLane space](../../homotopy-theory/is-eilenberg-maclane-space.md) $K(\mathbb Z/(p),1)$ for the [cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) of order $p$. Then the [mod $p$ cohomology](../../homology-cohomology/singular-cohomology-coefficients.md) of $B$, with the [cup product](../../homology-cohomology/cup-product.md), is the graded ring

$$
H^*(B;\mathbb F_p)\cong\mathbb F_p[x]\otimes\Lambda(y),\qquad |y|=1,\quad |x|=2,
$$

the tensor product of a polynomial ring on a class $x$ of degree $2$ and the exterior algebra $\Lambda(y)$ on a class $y$ of degree $1$.

## Depends on

- [Eilenberg–MacLane space](../../homotopy-theory/is-eilenberg-maclane-space.md)
- [Cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)
- [Singular cohomology with coefficients in an abelian group](../../homology-cohomology/singular-cohomology-coefficients.md)
- [The cup product in singular cohomology](../../homology-cohomology/cup-product.md)

## Proof depends on

- [A classifying space of $\mathbb Z/(p)$ with one cell in each dimension](classifying-space-with-one-cell-in-each-dimension.md)
- [The cellular chain complex of a CW complex](../../homology-cohomology/cellular-chain-complex.md)
- [Graded commutativity of the cup product](../../homology-cohomology/cup-product-graded-commutativity.md)

## Expansion

A good expansion computes the groups $H^k(B;\mathbb F_p)$ from the cellular cochains of a classifying space with one cell in each dimension, and the products: $y^2=0$ by graded commutativity of the cup product at an odd prime, and $x^k$ and $yx^k$ are nonzero for every $k\ge0$, for instance through the finite lens spaces and Poincaré duality, or through the cup product in the cohomology of the group $\mathbb Z/(p)$.

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Annals of Mathematics Studies 128, Princeton University Press, 1992, proof of Lemma 6.2.6, p. 64 (not read; unverified), for the ring and the degrees of its generators. Page numbers refer to the author's posted PDF dated 17 November 2026.
