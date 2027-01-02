# A perfect group with second homology $\mathbb Z\oplus\mathbb Z/2\mathbb Z$ from a super-perfect group

As on the page on [amalgams of super-perfect groups](second-homology-of-an-amalgam-of-super-perfect-groups.md), a group $Q$ is *super-perfect* if $H_1(Q,\mathbb Z)=0$ and $H_2(Q,\mathbb Z)=0$.

There is an algorithm that takes a [finite presentation](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) $\langle X\mid R\rangle$ of a super-perfect group $S$ and returns a finite presentation with $8|X|$ generators of a perfect group $T$ such that

1. if $S$ is trivial, then $T$ is trivial;
2. if $S$ is not trivial, then $H_2(T,\mathbb Z)\cong\mathbb Z\oplus\mathbb Z/2\mathbb Z$.

So $H_2(T,\mathbb Z)=0$ if and only if $S$ is trivial. In the second case $T$ is an amalgamated free product of two copies of a super-perfect group along a copy of the Klein bottle group $\langle x,y\mid xyx^{-1}=y^{-1}\rangle$, whose abelianization is $\mathbb Z\oplus\mathbb Z/2\mathbb Z$.

## Depends on

- [The Schur multiplier of a group](../../finite-p-groups/schur-multipliers-of-p-groups/schur-multiplier.md)
- [Finitely presented group](../../presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Second homology of an amalgamated free product of two super-perfect groups](second-homology-of-an-amalgam-of-super-perfect-groups.md), for super-perfect groups

## Proof depends on

- [Second homology of an amalgamated free product of two super-perfect groups](second-homology-of-an-amalgam-of-super-perfect-groups.md)
- [Universal central extensions of finitely presented perfect groups are computable](../../presentations-and-decision-problems/isomorphism-recognition-and-search-problems/search-problems-for-finite-presentations/universal-central-extensions-of-perfect-groups-are-computable.md)
- [Each factor injects after amalgamation](../../presentations-and-decision-problems/products-extensions-and-words-in-presented-group/factors-embed-in-a-free-product-with-amalgamatio/factor-map.md)
- [The order of syllable reductions does not affect the reduced word](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/free-products-and-amalgams/independence-of-syllable-reduction.md), for an element of infinite order in a free product
- [Presentation of a free product of presented groups](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/free-products-and-amalgams/presentation-of-a-free-product.md)

## Expansion

The construction and its proof are derived here; no further steps need pages. Compare it with the construction in the article cited below.

## Sources

- C. McA. Gordon, *Some embedding theorems and undecidability questions for groups*, in Combinatorial and Geometric Group Theory (Edinburgh, 1993), London Mathematical Society Lecture Note Series 204, Cambridge University Press, 1995, pp. 105–110 (not read; unverified): background, for another construction of such groups.
- The construction and its proof are derived here.
