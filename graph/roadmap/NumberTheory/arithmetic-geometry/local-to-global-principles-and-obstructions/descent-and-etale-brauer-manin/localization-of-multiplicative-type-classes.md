# Poitou–Tate exactness at the local torsor classes

Let $K$ be a number field, $S$ a $K$-group of multiplicative type and $\widehat S$ its character module. Write $P^1(S)$ for the restricted product of $H^1(K_v,S)$ over all places, using the images of $H^1(\mathcal O_v,\mathcal S)$ outside a finite set containing the archimedean places. Here $\mathcal S$ is a smooth model of multiplicative type away from that set and $\mathcal O_v$ is the local valuation ring.

A family $(c_v)\in P^1(S)$ comes from a single $c\in H^1(K,S)$ if and only if

$$
\sum_v\operatorname{inv}_v(a_v\smile c_v)=0\quad\text{for every }a\in H^1(K,\widehat S).
$$

Here $a_v$ is the localization of $a$, and the cup product uses character evaluation $\widehat S\times S\to\mathbb G_m$. For a torus the middle term is the direct sum of the local groups.

## Depends on

- [The type of a torsor under a group of multiplicative type](torsor-character-type.md)
- [Local invariants and global reciprocity](../hasse-principle-and-brauer-groups/brauer-hasse-noether-exact-sequence.md)

## Proof depends on

- [Local pairings of a Galois module and its dual over a number field](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/local-pairings-of-a-module-and-its-dual.md), for the finiteness of the sum and the necessity of the condition
- [Galois groups with restricted ramification and their modules](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/galois-groups-with-restricted-ramification.md), for the unramified classes
- [Points of smooth schemes lift over Henselian local rings](../../../../AlgebraicGeometry/schemes-and-morphisms/properties-of-morphisms/exists-comp-eq-id-and-spec-map-comp-eq-o.md), for the comparison of $H^1(\mathcal O_v,\mathcal S)$ with the unramified classes
- [Poitou–Tate exact sequence](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/poitou-tate-exact-sequence.md), for finite $S$
- [Cohomology as a direct limit over finite quotients](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-as-a-direct-limit-over-finite-quotients.md), for the finite unramified levels of the integral classes

## Expansion

The local pairings, their vanishing on the integral classes outside finitely many places, and the necessity of the condition have a page, listed first under Proof depends on. For finite $S$ the sufficiency is the exactness of the Poitou–Tate sequence at the restricted product. It remains to give pages for:

- the sufficiency of the condition when $S$ is a torus;
- the sufficiency for a group $S$ of positive dimension with a nontrivial finite component group, treated separately from tori;
- the vanishing of $H^1(\mathcal O_v,\mathcal S)$ for a torus, which makes the middle term a direct sum.

## Sources

- D. Harari and A. N. Skorobogatov, [*Descent theory for open varieties*](https://arxiv.org/pdf/1012.1765v1), London Mathematical Society Lecture Note Series **405** (2013), 250–279. Locations in arXiv:1012.1765v1: proof of Proposition 3.1, p. 14, and the restricted product and proof of Proposition 3.3, p. 16, with no places omitted.
- J.-L. Colliot-Thélène and J.-J. Sansuc, [*La descente sur les variétés rationnelles, II*](https://www.imo.universite-paris-saclay.fr/~jean-louis.colliot-thelene/DescenteII.pdf), *Duke Mathematical Journal* **54** (1987), 375–492, §3.0, pp. 465–466, especially (3.0.6)–(3.0.7), for tori.
