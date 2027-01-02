# Closed immersion factors of a finite map with split reduced fiber

Let $f:Y\to X$ be a finite morphism of schemes, let $x\in X$ and write $k=\kappa(x)$ for its residue field. Suppose the scheme-theoretic fiber is a disjoint union of $n$ reduced rational points, that is,

$$
Y\times_X\operatorname{Spec}k\ \cong\ \coprod_{i=1}^n\operatorname{Spec}k
$$

as $k$-schemes, for an integer $n\ge 0$. Then there are an étale map $U\to X$ with $U$ affine, a point $u\in U$ over $x$ inducing an isomorphism $k\to\kappa(u)$, and a decomposition

$$
Y\times_X U=\coprod_{i=1}^n V_i
$$

into open and closed subschemes of the pullback. Each $V_i\to U$ is a closed immersion whose image contains $u$. No flatness of $f$ is assumed.

In particular, for any finite unramified morphism $Y\to X$ and any $x\in X$, such a decomposition exists on a pointed étale neighborhood $(U,u)$ if the residue field extension at $u$ is allowed to be nontrivial. Here unramified means locally of finite type and formally unramified. In both cases an empty fiber at $x$ gives $n=0$ and an empty pullback over the whole neighborhood.

## Depends on

- [Finiteness and local finite type](../../../../schemes-and-morphisms/properties-of-morphisms/finiteness-presentation-and-separatedness/finiteness-from-integrality-and-local-finite-typ/statement.md)
- [The affine test for formal unramifiedness](../../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/formally-unramified-morphisms/the-affine-test-for-formal-unramifiedness.md)
- [Étale morphisms of schemes](../../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md)
- [The residue field of a scheme at a point](../../../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/the-residue-field-of-a-scheme-at-a-point/statement.md)
- [Closed immersion of schemes](../../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/closed-and-open-immersions/closed-immersion-of-schemes.md)

## Proof depends on

- [Separating the points of a finite fibre by idempotents](separating-a-finite-fibre-by-idempotents.md)
- [Decomposition by a complete family of central idempotents](../../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/central-idempotents-split-a-semiring.md)
- [Right exactness of tensoring](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/right-exactness.md)
- [Tensor products of surjective module maps are surjective](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/surjections.md)
- [Local Nakayama](../../../../../RingTheory/modules/nakayama-and-finite-modules/local-nakayama.md)
- [The annihilator cuts out the support of a finite module](../../../../../RingTheory/local-rings/graduate-commutative-algebra/supports-and-annihilators/finite-module.md)
- [Splitting a finite unramified fiber over a pointed étale neighborhood](splitting-a-finite-unramified-fiber-over-a-pointed-etale-neighborhood.md), for the unramified case.

## Sources

- The result is derived here. The linked pages supply the conventions for scheme maps.
  For the criterion for étaleness, see the mathlib Community, *mathlib4*, revision
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `AlgebraicGeometry.Etale.iff_flat_and_formallyUnramified`
  in `Mathlib/AlgebraicGeometry/Morphisms/Etale.lean`, lines 134–137.
- Locator inherited from the splitting theorem:
  The Stacks Project, <https://stacks.math.columbia.edu>, revision
  `a04446e57ec1fbc252a871afcec7752fb2807b14`, Lemma 41.17.3 (Tag 04HJ) (not read; unverified).
