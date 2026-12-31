# Group objects in the category of groups

Let $G$ be a group, written multiplicatively, and let $1$ also denote the trivial group. A *group object structure* on $G$ in the [category of groups](../../../Algebra/categories-of-algebraic-structures/groups-and-monoids/the-category-of-groups/statement.md) consists of three group homomorphisms

$$m \colon G \times G \to G, \qquad e \colon 1 \to G, \qquad i \colon G \to G,$$

where $G \times G$ is the [direct product](../../../GroupTheory/group-basics/products-and-standard-examples/direct-product-of-groups.md), such that for all $x, y, z \in G$, with $u = e(1)$,

$$m(m(x, y), z) = m(x, m(y, z)), \qquad m(x, u) = x = m(u, x), \qquad m(x, i(x)) = u = m(i(x), x).$$

The group $G$ has a group object structure if and only if $G$ is [abelian](../../../GroupTheory/group-basics/abelian-group.md). If $G$ is abelian, it has exactly one group object structure, namely

$$m(x, y) = xy, \qquad e(1) = 1, \qquad i(x) = x^{-1}.$$

## Expansion

Since $e$ is a homomorphism, $u$ is the identity $1$ of $G$. In $G \times G$ the pair $(x, y)$ is the product $(x, 1)(1, y)$ and also the product $(1, y)(x, 1)$. The homomorphism $m$ sends the first product to $xy$ and the second to $yx$, by the unit law. So $m(x, y) = xy = yx$, which proves that $G$ is abelian and determines $m$; the law for $i$ then gives $i(x) = x^{-1}$. In an abelian group the multiplication and the inversion are homomorphisms, so these three maps form a group object structure. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Eckmann and Hilton for groups in the category of groups, compare the statement with it and give the place.

## Depends on

- [The category of groups — definition](../../../Algebra/categories-of-algebraic-structures/groups-and-monoids/the-category-of-groups/statement.md)
- [Cartesian tensor product of groups — definition](../../../Algebra/categories-of-algebraic-structures/groups-and-monoids/cartesian-tensor-product-of-groups/statement.md)
- [Group](../../../GroupTheory/group-basics/group.md)
- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)
- [Direct product of two groups](../../../GroupTheory/group-basics/products-and-standard-examples/direct-product-of-groups.md)
- [Multiplication-preserving maps and group homomorphisms](../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)

## Proof depends on

None.

## Sources

- B. Eckmann and P. J. Hilton, *Group-like structures in general categories I: Multiplications and comultiplications*, Mathematische Annalen 145 (1962), 227–255 (not read; unverified).
- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics 5, Springer, 1998 (not read; unverified).
