# Continuous homomorphisms between Lie groups over the p-adic numbers

Let $p$ be a prime and let $G$ and $G'$ be [Lie groups](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md) of finite dimension over $\mathbb{Q}_p$: groups that are also analytic manifolds, modelled on $\mathbb{Q}_p^d$ and $\mathbb{Q}_p^{d'}$ with integers $d, d' \ge 0$, and whose multiplication and inversion are analytic. Then every continuous group homomorphism $f : G \to G'$ is an analytic map.

In particular, if a continuous group homomorphism $G \to G'$ is bijective with a continuous inverse, then the inverse is analytic too. So a topological group has at most one structure of an analytic manifold of finite dimension over $\mathbb{Q}_p$ that induces its topology and makes it a Lie group.

## Expansion

Let $X$ be a small vector in the tangent space of $G$ at the identity. The map $t \mapsto f(\exp(tX))$ is a continuous homomorphism from $\mathbb{Z}_p$ to $G'$ with values near the identity. In the exponential coordinates of $G'$ it is therefore $t \mapsto tY$ for a vector $Y$, first for integers $t$ and then, by continuity, for all $t \in \mathbb{Z}_p$. For a basis $X_1, \dots, X_d$ of small vectors the elements of $G$ near the identity are the products $\exp(t_1 X_1) \cdots \exp(t_d X_d)$ with small $t_i \in \mathbb{Z}_p$, and the $t_i$ are analytic coordinates, by the inverse function theorem for analytic maps over $\mathbb{Q}_p$. In these coordinates $f$ is the map to $\exp(t_1 Y_1) \cdots \exp(t_d Y_d)$, which is analytic. Translations carry this from the identity to every point of $G$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Serre's lecture notes and in the third chapter of Bourbaki's book for the theorem that continuous homomorphisms of Lie groups over the $p$-adic numbers are analytic, compare the statement with them and give the places.

## Depends on

- [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md)
- [Smooth manifolds and the order of differentiability](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [The field of p-adic numbers](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [A convergent local multilinear expansion](../../../../Analysis/calculus-in-normed-spaces/analytic-maps/analytic-maps-on-normed-spaces/a-convergent-local-multilinear-expansion.md), for analytic maps

## Proof depends on

- [Exponential map and logarithm of a Lie group over the p-adic numbers](exponential-map-and-logarithm.md)
- [A Lie group is a topological group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/a-lie-group-is-a-topological-group.md)
- [Substitution preserves local analyticity](../../../../Analysis/calculus-in-normed-spaces/analytic-maps/composition-of-analytic-maps/substitution-preserves-local-analyticity.md)

## Sources

- J.-P. Serre, *Lie Algebras and Lie Groups*, 2nd ed., Lecture Notes in Mathematics 1500, Springer, 1992 (not read; unverified).
- N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1–3*, Springer, 1989 (not read; unverified).
