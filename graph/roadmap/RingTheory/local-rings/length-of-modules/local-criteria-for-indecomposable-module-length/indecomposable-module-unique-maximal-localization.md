# Indecomposable modules are concentrated at one Artinian valuation localization

**Lemma (Couchot, localization step in the proof of Theorem 3.4).** Let $R$ be a commutative ring with identity. Suppose that for each maximal ideal $P$, the ideals of the localization $R_P$ are totally ordered by inclusion and every descending chain of these ideals stabilizes. For each nonzero indecomposable unital $R$-module $M$, there is exactly one maximal ideal $P$ for which $M_P=(R\setminus P)^{-1}M$ is nonzero. At that ideal the localization map $M\to M_P$ is an isomorphism of $R$-modules.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Indecomposable modules](../../../../GroupTheory/group-rings/projective-modules-over-group-rings/is-indecomposable.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)

## Proof depends on

- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md), to deduce from the Artinian localizations that every prime ideal of $R$ is maximal, as in the proof of Theorem 3.4, p. 6. Since $M\ne0$, the ring $R$ is nonzero, so its Krull dimension is zero.
- [The nilradical cleanness criterion for every prime ideal to be maximal](../../../commutative-rings/clean-commutative-rings/nilradical.md): zero-dimensional commutative rings are clean. All their prime ideals are maximal, so they are clean relative to the nilradical, which is stronger than clean. Couchot has the statement in §1, Theorem 1.1, p. 2: the preceding paragraph notes that these rings satisfy condition (2), which implies cleanness by (2) ⇒ (3).
- [Indecomposable modules over a clean ring localize at one maximal ideal](indecomposable-modules-over-a-clean-ring-localize-at-one-maximal-ideal.md): over a clean ring, a nonzero indecomposable module has exactly one maximal ideal in its support and the localization map there is an isomorphism. This is Couchot, §3, Proposition 3.2, (2) ⇒ (1) and the assertion following the equivalence, p. 4.
- [Maximal localization maps of a Gelfand ring are surjective](gelfand-maximal-localization-surjective.md), for surjectivity of $R\to R_P$ and hence of $M\to M_P$, not for uniqueness of the maximal ideal in the support.

## Sources

- François Couchot, [*Indecomposable Modules and Gelfand Rings*](https://doi.org/10.1080/00927870601041615), *Communications in Algebra* **35** (2007), 231–241. [arXiv:math/0510068v2](https://arxiv.org/pdf/math/0510068v2), §1, introductory discussion and Theorem 1.1, (2) ⇒ (3), p. 2; §2, p. 3, for the valuation-ring convention; §3, Proposition 3.1, (2) ⇒ (3), and Proposition 3.2, (2) ⇒ (1) and the localization assertion, p. 4; localization step in the proof of Theorem 3.4, (8) ⇒ (1), (6), and (7), p. 6.
