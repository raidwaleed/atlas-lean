# Elements of finite order in a group with finite conjugacy classes

Let $G$ be a group in which the conjugacy class $\{gxg^{-1} : g \in G\}$ of every element $x$ is finite, and let $T$ be the set of the elements of $G$ that have [finite order](../../orders-and-spectra/element-orders/order-of-an-element.md). Then $T$ is a [subgroup](../../group-basics/subgroup.md) of $G$, and $T$ contains the [commutator subgroup](../../commutators-and-engel-conditions/commutator-subgroup.md) $[G, G]$.

## Expansion

Let $a, b \in T$. The union of the conjugacy classes of $a$ and $b$ is a finite set of elements of finite order, and it is closed under conjugation. By Dietzmann's lemma it generates a finite subgroup, and this subgroup contains $ab$ and $a^{-1}$. So $T$ is a subgroup. Now let $x \in [G, G]$. Then $x$ is in $[H, H]$ for a finitely generated subgroup $H$ of $G$. The centralizer in $H$ of each generator of $H$ has finite index in $H$, so the intersection of these centralizers over a finite generating set of $H$, which is the centre of $H$, has finite index in $H$. By Schur's theorem $[H, H]$ is finite, so $x$ has finite order. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Robinson's book for the elements of finite order in a group with finite conjugacy classes, compare the statement with it and give the place.

## Depends on

- [Group](../../group-basics/group.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Order of an element of a group](../../orders-and-spectra/element-orders/order-of-an-element.md)
- [Commutator subgroup of a group](../../commutators-and-engel-conditions/commutator-subgroup.md)

## Proof depends on

- [Dietzmann's lemma on finite normal sets of elements of finite order](dietzmann-lemma.md)
- [Schur's theorem on finite central quotients](../../sylow-and-hall-subgroups/transfer-and-normal-p-complements/schur-finite-central-quotient.md)
- [An orbit is in bijection with the cosets of the stabilizer](../../permutation-groups/group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md), for the action by conjugation
- [Restricting a finite-index subgroup](../../group-basics/coset-spaces-and-quotient-groups/multiplicativity-of-index-in-a-subgroup-chain/restricting-a-finite-index-subgroup.md)
- [Centralizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)
- [Center of a group](../../group-basics/group-center.md)
- [Finitely generated group](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)

## Sources

- B. H. Neumann, *Groups with finite classes of conjugate elements*, Proceedings of the London Mathematical Society (3) 1 (1951), 178–187 (not read; unverified).
- Derek J. S. Robinson, *A Course in the Theory of Groups*, Graduate Texts in Mathematics 80, Springer-Verlag, second edition, 1996 (not read; unverified).
