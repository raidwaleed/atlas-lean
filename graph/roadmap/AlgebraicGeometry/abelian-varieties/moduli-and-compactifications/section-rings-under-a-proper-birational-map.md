# Section rings under a proper birational map

Let $f:T\to Y$ be a proper morphism of noetherian schemes with $T$ reduced and $Y$ normal. Suppose it identifies a dense open of $T$ with a dense open of $Y$. Then $\mathcal O_Y\to f_*\mathcal O_T$ is an isomorphism. For every invertible sheaf $L$ on $Y$, pullback is an isomorphism of graded rings

$$S(Y,L)\xrightarrow{\sim}S(T,f^*L).$$

The schemes need not be connected.

## Depends on

- [Normal scheme](../../varieties-and-projective-geometry/topological-reconstruction-of-varieties/is-normal-scheme.md)
- [Line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- For an invertible sheaf $L$ on $Y$, write $S(Y,L)=\bigoplus_{j\ge0}\Gamma(Y,L^j)$, with tensor powers and multiplication of sections.
- [Birational morphism](../../not-yet-classified/birational-resolution/is-birational-morphism.md), in the dense open sense.

## Proof depends on

- [Standard results of coherent cohomology](../../birational-geometry/standard-results-of-coherent-cohomology.md), item 2, for finiteness of sections of the structure sheaf over each affine open of the target.
- [Projection formula for higher direct images](../../schemes-and-morphisms/sheaves-of-modules-on-schemes/tensor-products-of-module-sheaves/projection-formula-for-higher-direct-images.md), in degree zero for each tensor power.
- [Integral closure from the stalks](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/integral-morphisms-onto-normal-schemes/is-integrally-closed-of-is-integrally-cl.md), on integral affine opens.
- [Minimal primes under localization](../../../RingTheory/commutative-rings/minimal-primes-and-total-fractions/localization.md), to rule out intersecting components of a normal scheme.
- [The nilradical is the intersection of the prime ideals](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical-intersection-of-primes.md), for injectivity of restriction to a dense open on a reduced scheme.
- A noetherian space has finitely many irreducible components (Mathlib, `TopologicalSpace.NoetherianSpace.finite_irreducibleComponents`).
- Elements of a module-finite algebra are integral (Mathlib, `IsIntegral.of_finite`).

## Expansion

Check the normality and density hypotheses for the application. Work on an integral affine open of $Y$. Restriction to the common open embeds the sections upstairs in the fraction field downstairs. Use finiteness and integral closure, then identify the degreewise maps with pullback in line bundle frames.

## Sources

- K.-W. Lan, *Integral models of toroidal compactifications with projective cone decompositions*, IMRN 2017, for the application to the Hodge section ring. The argument here is for schemes.
