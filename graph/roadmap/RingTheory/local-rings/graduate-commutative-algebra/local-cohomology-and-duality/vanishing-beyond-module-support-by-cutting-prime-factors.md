# Vanishing beyond module support by cutting prime factors

Let $R$ be a commutative Noetherian ring with identity, $I \subseteq R$ an ideal, and $M$ a
finitely generated $R$-module. Grothendieck's vanishing theorem for local cohomology states
that for every integer $i \ge 0$,

$$
H^i_I(M) = 0 \quad\text{if } i > \dim \operatorname{Supp}(M).
$$

In particular, $H^i_I(M) = 0$ for $i > \dim R$. The dimension of the support is $-\infty$
for the zero module. If the support has infinite dimension, the bound imposes no vanishing.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Local cohomology of a module](local-cohomology.md)
- [Support of a module](../../../modules/module-support.md)
- [Dimension measured by prime chains in the support](../../krull-dimension/krull-dimension-of-the-support-of-a-module/prime-chains-in-the-support.md)
- [Krull dimension of a commutative semiring](../../krull-dimension/krull-dimension.md)

## Proof depends on

- [Prime filtration of a finitely generated module over a Noetherian commutative ring](../../../noetherian-and-artinian-rings/associated-primes-of-modules/prime-filtration-existence.md)
- [The support dimension of a quotient ring as a module](../../krull-dimension/krull-dimension-of-the-support-of-a-module/dimension-of-a-cyclic-quotient.md)
- [Cohomological dimension of a Noetherian space from its irreducible components](cohomological-dimension-of-a-noetherian-space-from-its-irreducible-components.md)
- [Supported cohomology of an affine module by injective resolutions](supported-cohomology-of-an-affine-module-by-injective-resolutions.md)
- [Module support dimension is bounded by ring dimension](../../krull-dimension/krull-dimension-of-the-support-of-a-module/bound-by-the-ring-dimension.md)

## Sources

- The module bound is derived here using the linked conventions for support and local cohomology.
- For the bound on cohomology with support in $V(I)$ for a finitely generated ideal of an
  arbitrary commutative ring: The Stacks Project, version a04446e (28 July 2026), Section 51.4
  (Cohomological dimension), Lemma 51.4.7, <https://stacks.math.columbia.edu/tag/0DX6> (not read; unverified).
- For the comparison with $H^i_I$ over a Noetherian ring: The Stacks Project, version a04446e
  (28 July 2026), Section 47.10 (Local cohomology for Noetherian rings), Lemma 47.10.1,
  <https://stacks.math.columbia.edu/tag/0BJD> (not read; unverified).
