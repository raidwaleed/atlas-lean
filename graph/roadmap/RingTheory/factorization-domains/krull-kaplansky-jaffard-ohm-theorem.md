# Krull–Kaplansky–Jaffard–Ohm theorem on groups of divisibility

A lattice-ordered abelian group is an [abelian group](../../GroupTheory/group-basics/abelian-group.md) $G$, written additively, with a partial order $\le$ such that $\alpha \le \beta$ implies $\alpha + \gamma \le \beta + \gamma$ for all $\alpha, \beta, \gamma \in G$ and such that $G$ with this order is a [lattice](../../Order/lattices-boolean-algebras/lattice-order.md).

For every lattice-ordered abelian group $G$ there are a [Bézout domain](b-zout-rings-and-domains/bezout-property.md) $D$, that is, an integral domain in which every finitely generated ideal is principal, and an isomorphism of groups $\varphi$ from the [group of divisibility](group-of-divisibility.md) $G(D)$ onto $G$ such that $\alpha \le \beta$ if and only if $\varphi(\alpha) \le \varphi(\beta)$, for all $\alpha, \beta \in G(D)$.

## Expansion

A lattice-ordered abelian group is torsion-free, so the group algebra $\mathbb{Q}[G]$ is an integral domain. Let $K$ be its field of fractions. For a nonzero $f \in \mathbb{Q}[G]$ let $v(f)$ be the meet in $G$ of the finitely many elements that occur in $f$ with a nonzero coefficient. The main step is $v(fg) = v(f) + v(g)$. After a translation one can assume $v(f) = v(g) = 0$, so that $\delta = v(fg) \ge 0$. If $\delta > 0$, Zorn's lemma gives a convex subgroup $H$ of $G$ that is closed under meets and joins, does not contain $\delta$, and is maximal with these properties. Then $G / H$ is totally ordered. So the part $f_0$ of $f$ with exponents in $H$ is not zero, and all other exponents of $f$ are positive modulo $H$. The same holds for $g$ and its part $g_0$. The part of $fg$ with exponents in $H$ is $f_0 g_0 \ne 0$, so some $h \in H$ satisfies $h \ge \delta > 0$. Since $H$ is convex, $\delta \in H$, a contradiction. Now $v$ extends to a homomorphism from $K \setminus \{0\}$ onto $G$, and $D$ consists of $0$ and the $x$ with $v(x) \ge 0$. It is a ring, its units are the $x$ with $v(x) = 0$, and its field of fractions is $K$. If $x, y \in D$ are nonzero, then $v(x + cy)$ is the meet of $v(x)$ and $v(y)$ for all but finitely many $c \in \mathbb{Q}$, and for such a $c$ the element $x + cy$ generates the ideal $(x, y)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Fuchs and Salce and in the book of Gilmer for the realisation of a lattice-ordered abelian group as a group of divisibility of a Bézout domain, compare the statement with them and give the places.

## Depends on

- [The group of divisibility of a domain](group-of-divisibility.md)
- [The Bézout property for finitely generated left ideals](b-zout-rings-and-domains/bezout-property.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../Algebra/rings-and-fields/domain.md)
- [Abelian group](../../GroupTheory/group-basics/abelian-group.md)
- [Isomorphism of groups](../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Partially ordered set](../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- [Lattice: an ordered set in which every two elements have a join and a meet](../../Order/lattices-boolean-algebras/lattice-order.md)

## Proof depends on

- [The integer group ring of a torsion-free abelian group is a domain](../../GroupTheory/group-rings/integral-group-ring-of-a-torsion-free-abelian-group.md), from which $\mathbb{Q}[G]$ is obtained by inverting the nonzero integers
- [Torsion-free abelian group](../../GroupTheory/abelian-groups/direct-sum-cancellation-for-torsion-free-abelian/is-torsion-free-add-group.md)
- [Zorn's lemma](../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)
- [Two generators suffice to test the Bézout property](b-zout-rings-and-domains/two-generator-test.md)

## Related topics

- [l-ideals of a lattice-ordered abelian group](../../GroupTheory/orderable-groups/elementary-theory-of-l-ideal-lattices/is-lideal.md)

## Sources

- L. Fuchs and L. Salce, *Modules over Non-Noetherian Domains*, Mathematical Surveys and Monographs 84, American Mathematical Society, 2001 (not read; unverified).
- R. Gilmer, *Multiplicative Ideal Theory*, Marcel Dekker, 1972 (not read; unverified).
