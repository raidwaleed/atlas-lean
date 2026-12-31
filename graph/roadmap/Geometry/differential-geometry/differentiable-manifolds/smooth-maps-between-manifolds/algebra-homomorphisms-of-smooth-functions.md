# Unital homomorphisms between algebras of smooth real functions on finite-dimensional Hausdorff second-countable smooth manifolds without boundary are induced by smooth maps

Let $M$ and $N$ be Hausdorff, second-countable smooth real manifolds without boundary, of finite dimension. Let $C^\infty(M)$ and $C^\infty(N)$ be the real algebras of smooth functions $M \to \mathbb{R}$ and $N \to \mathbb{R}$, with pointwise operations. Let

$$\Phi\colon C^\infty(N) \to C^\infty(M)$$

be a homomorphism of real algebras with $\Phi(1) = 1$. Then there is exactly one [smooth map](smooth-map-between-manifolds/map-of-class-cn.md) $F\colon M \to N$ such that

$$\Phi(g) = g \circ F \qquad \text{for every } g \in C^\infty(N).$$

No continuity of $\Phi$ is assumed.

## Expansion

For a point $p$ of $M$, the map $g \mapsto \Phi(g)(p)$ is a unital homomorphism $\chi\colon C^\infty(N) \to \mathbb{R}$. If $\chi$ were not the evaluation at a point of $N$, then, with a smooth function on $N$ whose sublevel sets are compact, a finite sum of squares of functions in the kernel of $\chi$ would be positive on all of $N$, so invertible, which is impossible. The point is unique because smooth functions separate the points of $N$. This defines $F$, and $F$ is smooth because every $g \circ F$ is. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Nestruev's book for the correspondence between smooth maps and homomorphisms of the algebras of smooth functions, compare the statement with it and give the place.

## Depends on

- [Smooth manifolds and the order of differentiability](../smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Map of class C^n between charted spaces](smooth-map-between-manifolds/map-of-class-cn.md)

## Proof depends on

- [Smooth exhaustion functions](../smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-pos-is-compact-preimag.md)
- [Smooth separation of disjoint closed sets](../smooth-bump-functions-and-partitions-of-unity/smooth-partition-of-unity/smooth-separation-of-disjoint-closed-sets.md)
- [Smoothness detected by real functions](cont-mdiff-iff-forall-cont-mdiff-comp.md)

## Sources

- J. Nestruev, *Smooth Manifolds and Observables*, Graduate Texts in Mathematics 220, Springer, 2003 (not read; unverified).
