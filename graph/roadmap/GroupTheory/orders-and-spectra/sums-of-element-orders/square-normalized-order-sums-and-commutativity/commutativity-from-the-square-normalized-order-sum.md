# Commutativity from the square-normalized order sum

Let $G$ be a finite group. If

$$
\sigma(G)>\frac{27}{64},
$$

then $G$ is [abelian](../../../group-basics/abelian-group.md). The inequality is strict: the [quaternion group](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/groups-of-small-order/quaternion-group.md) $Q_8$ has order $8$ and $\psi(Q_8) = 27$, so $\sigma(Q_8) = 27/64$, and it is not abelian; the constant cannot be lowered.

Here $\sigma(G) = \psi(G)/|G|^2$ is the [square-normalized order sum](../square-normalized-sum.md); its denominator is $|G|^2$, not $\psi(C_{|G|})$.

## Depends on

- [Normalization by the square of the group order](../square-normalized-sum.md)
- [Abelian group](../../../group-basics/abelian-group.md)
- [Quaternion group](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/groups-of-small-order/quaternion-group.md)

## Proof depends on

- [Nilpotency from the square-normalized order sum](../nilpotency-from-the-square-normalized-order-sum/square-threshold-nilpotent.md): $G$ is nilpotent, as $27/64 > 13/36$.
- [A square-normalized order sum at least one third forces a small cyclic index](../large-normalized-sum-small-index.md): $G$ is cyclic or has a cyclic subgroup of index two.
- [A group with a cyclic subgroup of index two splits over a cyclic normal subgroup of odd order](cyclic-index-two-splits-over-an-odd-cyclic-normal-subgroup.md): in the second case $G = C \rtimes H$, where $C$, cyclic and normal, has odd order and the Sylow $2$-subgroup $H$ has a cyclic maximal subgroup.
- [Characterizations of finite nilpotent groups](../../../commutators-and-engel-conditions/criteria-for-nilpotency/finite-nilpotent-groups/characterizations-of-finite-nilpotent-groups.md): $H$ is normal in the nilpotent group $G$.
- [Second isomorphism theorem for groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/second-isomorphism-theorem.md): $G/C \cong H$.
- [Order-sum bound under a normal quotient](../normal-quotient-bound.md): $\sigma(H) = \sigma(G/C) \ge \sigma(G)$.
- [Square-normalized order sums of 2-groups with a cyclic maximal subgroup](square-normalized-order-sums-of-2-groups-with-a-cyclic-maximal-subgroup.md): $H$ is cyclic or isomorphic to $C_2 \times C_2$.
- [Elements of two normal subgroups with trivial intersection commute](../../../group-basics/products-and-standard-examples/commuting-elements-of-disjoint-normal-subgroups.md), [commuting generators give an abelian subgroup](../../../group-basics/commuting-generators-give-an-abelian-subgroup.md) and the componentwise operation of the [direct product](../../../group-basics/products-and-standard-examples/direct-product-of-groups.md): $C$, $H$ and $G = CH$ are abelian, as is a cyclic $G$.
- [The groups of orders 2 to 15](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/groups-of-small-order/groups-of-orders-2-to-15.md), [a nonabelian group of order 8 is dihedral or quaternion](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/groups-of-small-order/nonabelian-groups-of-order-8.md) and [Lagrange's theorem](../../../group-basics/lagrange-theorem.md): $Q_8$ is not abelian, and its identity, its single element of order $2$ and its six elements of order $4$ give $\psi(Q_8) = 27$.

## Remarks

The source's claims beyond the statement above. The converse fails: there are cyclic groups with $\sigma$ below $211/3600$, under every threshold of the source's criteria (p. 3). The source asks for all finite groups $G$ with $\sigma(G) = 27/64$, and for the analogous equality cases of its other criteria (p. 4).

## Sources

- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, Israel J. Math. 238 (2020), 629–637, [doi:10.1007/s11856-020-2033-9](https://doi.org/10.1007/s11856-020-2033-9) (not read; unverified); read in [arXiv:1904.03340v1](https://arxiv.org/abs/1904.03340v1), whose numbering and pages are used: Theorem 1.1(b), with $\sigma(Q_8) = 27/64$ (p. 3), and its proof (p. 7); the remark on converses (p. 3) and the open problem (p. 4).
