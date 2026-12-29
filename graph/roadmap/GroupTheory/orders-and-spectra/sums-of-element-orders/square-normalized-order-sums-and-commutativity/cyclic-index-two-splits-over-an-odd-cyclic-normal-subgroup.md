# A group with a cyclic subgroup of index two splits over a cyclic normal subgroup of odd order

**Lemma (Tărnăuceanu, in the proof of Theorem 1.1(c)).** Let $G$ be a finite group containing an element $x$ whose [cyclic subgroup](../../../group-basics/cyclic-subgroup.md) $\langle x \rangle$ has [index](../../../group-basics/cosets-index-and-normality/subgroup-index.md) $2$ in $G$, and let $2^a$ be the largest power of $2$ dividing $|G|$. Then $G$ has a [cyclic](../../../group-basics/cyclic-groups/cyclic-group.md) [normal subgroup](../../../group-basics/normal-subgroup.md) $C$ of odd order $|G|/2^a$ and a [Sylow $2$-subgroup](../../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md) $H$ with $G = CH$ and $C \cap H = 1$, so that $G \cong C \rtimes H$, a [semidirect product](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md) for the action of $H$ on $C$ by conjugation. Moreover $H$ has a cyclic maximal subgroup, that is, a cyclic proper subgroup contained in no larger proper subgroup of $H$.

## Depends on

- [Cyclic group](../../../group-basics/cyclic-groups/cyclic-group.md)
- [Cyclic subgroups](../../../group-basics/cyclic-subgroup.md)
- [Index of a subgroup](../../../group-basics/cosets-index-and-normality/subgroup-index.md)
- [Normal subgroup](../../../group-basics/normal-subgroup.md)
- [Sylow subgroup](../../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md)
- [Semidirect product](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)

## Proof depends on

- [Lagrange's theorem](../../../group-basics/lagrange-theorem.md): the orders of $\langle x \rangle$, of its subgroups and of the products below.
- [Sylow existence](../../../sylow-and-hall-subgroups/sylow-existence.md): the subgroups of $\langle x \rangle$ of prime-power order, and the Sylow $2$-subgroup $H$.
- [A finite group is a p-group exactly when its order is a power of p](../../../finite-p-groups/basic-structure-of-finite-p-groups/a-finite-group-is-a-p-group-exactly-when-its-order-is-a-power-of-p.md): with Lagrange's theorem, a subgroup of $G$ whose order is the largest power of a prime $p$ dividing $|G|$ is a maximal $p$-subgroup, that is, a Sylow $p$-subgroup; this applies to the subgroups of $\langle x \rangle$ of odd prime-power order used below, and a subgroup of $2$-power order containing $H$ equals $H$.
- [Finite subgroups of a cyclic group are determined by their orders](../../../group-basics/cyclic-groups/finite-subgroups-of-cyclic-group-determined-by-order.md): a conjugate of a subgroup of $\langle x \rangle$ that lies in $\langle x \rangle$ equals it, so $\langle x \rangle$ normalizes each of its subgroups, and the subgroup of $\langle x \rangle$ of order $2^{a-1}$ is normal in $G$ because $\langle x \rangle$ is.
- [Indices multiply along a subgroup chain](../../../group-basics/coset-spaces-and-quotient-groups/multiplicativity-of-index-in-a-subgroup-chain/indices-multiply-along-a-subgroup-chain.md): the normalizer of each such subgroup has index at most $2$.
- [The number of Sylow p-subgroups is the index of the normalizer of one of them](../../../sylow-and-hall-subgroups/sylow-theorems/number-of-sylow-subgroups-is-the-index-of-a-normalizer.md) and [the number of Sylow p-subgroups is congruent to 1 modulo p](../../../sylow-and-hall-subgroups/sylow-theorems/number-of-sylow-subgroups-is-congruent-to-one.md): each odd prime has a single Sylow subgroup.
- [A unique Sylow p-subgroup is normal](../../../sylow-and-hall-subgroups/sylow-theorems/a-unique-sylow-subgroup-is-normal.md): those Sylow subgroups are normal.
- [Normality of the product of two normal subgroups](../../../group-basics/cosets-index-and-normality/normality-of-the-product-of-normal-subgroups.md): their product $C$ is normal.
- [Every subgroup of a cyclic group is cyclic](../../../group-basics/cyclic-groups/every-subgroup-of-a-cyclic-group-is-cyclic.md): $C$ and the maximal subgroup of $H$ are cyclic.
- [A subgroup of index two is normal](../../../group-basics/cosets-index-and-normality/index-two-subgroup-is-normal.md): $\langle x \rangle$ is normal in $G$.
- [The product of a subgroup and a normal subgroup](../../../group-basics/cosets-index-and-normality/product-with-normal-subgroup.md) and [the second isomorphism theorem](../../../group-basics/homomorphisms-and-isomorphism-theorems/second-isomorphism-theorem.md): $G = CH$, and the subgroup of $\langle x \rangle$ of order $2^{a-1}$ lies in $H$, where it has index $2$.
- [A group with a normal subgroup and a complement is a semidirect product](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/a-group-with-a-normal-subgroup-and-a-complement-is-a-semidirect-product.md): $G = C \rtimes H$.

## Sources

- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, Israel J. Math. 238 (2020), 629–637, [doi:10.1007/s11856-020-2033-9](https://doi.org/10.1007/s11856-020-2033-9) (not read; unverified); read in [arXiv:1904.03340v1](https://arxiv.org/abs/1904.03340v1), whose numbering and pages are used: the cyclic normal $2$-complement and the cyclic maximal subgroup of the Sylow $2$-subgroup in the proof of Theorem 1.1(c) (pp. 6–7).
