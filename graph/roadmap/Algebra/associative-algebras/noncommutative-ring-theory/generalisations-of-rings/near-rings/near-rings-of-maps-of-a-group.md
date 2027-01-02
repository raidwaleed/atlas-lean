# Near-rings of maps of a group into itself

A *right near-ring* is a set $N$ with an addition and a multiplication such that $(N, +)$ is a [group](../../../../../GroupTheory/group-basics/group.md), written additively but not assumed to be abelian, the multiplication is associative, and

$$
(a + b)c = ac + bc \quad \text{for all } a, b, c \in N.
$$

An identity for the multiplication is not required, and neither is the other distributive law. The *zero-symmetric part* of $N$ is $N_0 = \{n \in N : n0 = 0\}$, where $0$ is the neutral element of $(N, +)$. It is a subgroup of $(N, +)$ and closed under the multiplication, so it is a right near-ring.

Let $(G, +)$ be a group, not assumed to be abelian. The set $M(G)$ of all maps $G \to G$ is a right near-ring with the operations

$$
(f + g)(x) = f(x) + g(x), \qquad (fg)(x) = f(g(x)) \qquad (x \in G),
$$

and the identity map is an identity for its multiplication. Its zero-symmetric part is

$$
M_0(G) = \{f \in M(G) : f(0) = 0\},
$$

the near-ring of the zero-preserving maps of $G$.

## Expansion

The formula $((f + g)h)(x) = f(h(x)) + g(h(x))$ gives the distributive law for $M(G)$. The product of a map $f$ and the zero map is the constant map with the value $f(0)$, so it is the zero map exactly when $f(0) = 0$. In any right near-ring $0c = 0$ for all $c$, by the distributive law. If $m0 = n0 = 0$, then $(m - n)0 = 0$ and $(mn)0 = m(n0) = 0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Pilz's book for the near-ring of all maps of a group and for the zero-symmetric part of a near-ring, compare the definitions and the side of the distributive law with it and give the places.

## Depends on

- [Group](../../../../../GroupTheory/group-basics/group.md)
- [Subgroup](../../../../../GroupTheory/group-basics/subgroup.md)

## Proof depends on

None.

## Related topics

- [Endomorphisms of an abelian group form a ring](../../../../../GroupTheory/semigroups-and-monoids/monoid-homomorphisms-and-their-products/endomorphism-semiring-of-a-commutative-additive/endomorphisms-of-an-abelian-group-form-a-ring.md)

## Sources

- G. Pilz, *Near-Rings: The Theory and Its Applications*, North-Holland Mathematics Studies 23, North-Holland, 1977 (not read; unverified).
