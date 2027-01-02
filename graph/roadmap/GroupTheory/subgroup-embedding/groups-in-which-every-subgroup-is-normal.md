# Groups in which every subgroup is normal

Let $G$ be a group, finite or infinite, and let $Q_8 = \langle x, y \mid x^4 = 1, \ y^2 = x^2, \ yxy^{-1} = x^{-1} \rangle$ be the [quaternion group](../finite-p-groups/is-generalized-quaternion.md) of order $8$. Every [subgroup](../group-basics/subgroup.md) of $G$ is [normal](../group-basics/normal-subgroup.md) in $G$ if and only if one of the following two conditions holds.

1. $G$ is [abelian](../group-basics/abelian-group.md).
2. $G$ is isomorphic to a [direct product](../group-basics/products-and-standard-examples/direct-product-of-groups.md) $Q_8 \times A \times B$, where $A$ is an abelian group with $a^2 = 1$ for all $a \in A$ and $B$ is an abelian group in which every element has finite odd order.

The groups $A$ and $B$ may be trivial, and they may be infinite.

## Expansion

In case 2 a conjugate of $(q, a, b)$ is $(q, a, b)$ or $(q^{-1}, a, b)$, and both are powers of $(q, a, b)$, by the Chinese remainder theorem. So every subgroup is normal. Conversely, let all subgroups of $G$ be normal and let $G$ not be abelian. If $x$ and $y$ do not commute, then their commutator $c$ lies in $\langle x \rangle$ and in $\langle y \rangle$, so it commutes with both. Since $c$ is a power $x^r$ with $r \ne 0$, one gets $c^r = 1$, and $x$ has finite order. An element $z$ of the centre has finite order too, because $zx$ does not commute with $y$. So all elements of $G$ have finite order. Now choose $x$ and $y$ that do not commute with the least possible sum of their orders. A computation with powers of $x$, $y$ and $x^{-k}y$ for a suitable integer $k$ shows that they generate a subgroup $Q$ isomorphic to $Q_8$. Conjugation by an element of $G$ maps $x$ to $x$ or $x^{-1}$ and $y$ to $y$ or $y^{-1}$, as conjugation by a suitable element of $Q$ does. So $G = QC$, where $C$ is the centralizer of $Q$. If $g \in C$ satisfies $g^4 = 1$, then $gx$ does not commute with $y$, and this gives $(gx)^2 = x^2$ and $g^2 = 1$. So $C$ has no element of order $4$. Then $C$ is abelian, because otherwise it would contain a copy of $Q_8$. The elements of $C$ of odd order form $B$, and $A$ is a complement of $\langle x^2 \rangle$ in the group of the elements $g \in C$ with $g^2 = 1$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Dedekind's article for the finite groups and in Baer's article for the infinite groups in which every subgroup is normal, compare the statement with them and give the places.

## Depends on

- [Subgroup](../group-basics/subgroup.md)
- [Normal subgroup](../group-basics/normal-subgroup.md)
- [Abelian group](../group-basics/abelian-group.md)
- [Generalized quaternion group](../finite-p-groups/is-generalized-quaternion.md)
- [Direct product of two groups](../group-basics/products-and-standard-examples/direct-product-of-groups.md)
- [Order of an element of a group](../orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

- [Centralizer of a subset of a group](../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)
- [Center of a group](../group-basics/group-center.md)
- [Recognition of a finite internal direct product](../group-basics/products-and-standard-examples/recognizing-a-finite-internal-direct-product.md)

## Sources

- R. Dedekind, *Ueber Gruppen, deren sämmtliche Theiler Normaltheiler sind*, Mathematische Annalen 48 (1897), 548–561 (not read; unverified).
- R. Baer, *Situation der Untergruppen und Struktur der Gruppe*, Sitzungsberichte der Heidelberger Akademie der Wissenschaften, Mathematisch-Naturwissenschaftliche Klasse, 1933, no. 2, 12–17 (not read; unverified).
