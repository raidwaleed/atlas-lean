# When squaring preserves a single spectral coordinate

Let $\mu$ be a finite positive Borel measure on $\mathbb R$ and $q(x)=x^2$. Push forward the restrictions of $\mu$ to $[0,\infty)$ and $(-\infty,0)$ by $q$, obtaining measures $\nu_+$ and $\nu_-$ on $[0,\infty)$. Put $\nu=\nu_++\nu_-$. All $L^2$ spaces here consist of complex-valued square-integrable classes. Then the isometry

$$
J:L^2(\nu)\longrightarrow L^2(\mu),\qquad Jg(x)=g(x^2),
$$

is onto **if and only if** $\nu_+$ and $\nu_-$ are mutually singular. The unitary spectral coordinates for multiplication by $x^2$ are the pair $Vh=\big(h(\sqrt y),\,h(-\sqrt y)\big)$, $y\in[0,\infty)$, which defines a unitary map $V$ from $L^2(\mu)$ onto $L^2(\nu_+)\oplus L^2(\nu_-)$; in general $L^2(\mu)$ is not unitarily equivalent to $L^2(\nu)\oplus L^2(\nu)$. The first branch includes any atom at zero; the second has none. In the pair of coordinates $Vh$ the operator multiplies both functions by the variable $y$, on their maximal multiplication domains.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Mutually singular vector measures](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/mutually-singular-measures/mutually-singular.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Inner product on a finite ℓ² product of inner product spaces](../../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md)
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [Separation by a measurable set](../../../../MeasureTheory/absolute-continuity-densities/mutually-singular-measures/separation-by-a-measurable-set.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Transporting a measure along a function](../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [The measure restricted to a subset](../../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [Maximal multiplication operator on $L^2$](../../integral-and-multiplication/free-laplacian/maximal-multiplication-operator.md): take $d=1$ and finite Borel measures.
- [A norm-preserving semilinear map](../../../banach-spaces/normed-spaces/linear-isometries-of-normed-spaces/a-norm-preserving-semilinear-map.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Inner product on a finite ℓ² product of inner product spaces](../../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [Integration against an image measure](../../integral-and-multiplication/pushforward-coordinates-for-real-multipliers/integration-against-an-image-measure.md): extend test functions on $[0,\infty)$ by zero on the negative half-line. Apply to each restriction and to $\mu$ itself.
- [Finite additivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md): splitting a preimage at zero gives $q_*\mu=\nu_++\nu_-$.
- [Pullback by a measure-preserving map is an isometry on $L^p$](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/pullback-by-a-measure-preserving-map-is-an-isometry.md): the isometry of $J$.
- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Measurability of nondecreasing functions](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/monotone-measurable.md): for the square root on the nonnegative half-line.
- [Equality with a real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt-eq-iff-eq-sq.md)
- [Two measurable branches for a real multiplier](two-measurable-branches-for-a-real-multiplier.md): take $E_1=[0,\infty)$, $E_2=(-\infty,0)$, $b_1(y)=\sqrt y$, $b_2(y)=-\sqrt y$ for $y\ge0$, and $a(y)=y$.
- [When the diagonal map for a sum of measures is onto](when-the-diagonal-map-for-a-sum-of-measures-is-onto.md): $VJ$ takes the same representative in both coordinates.
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)
- [Integral against a point mass](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/dirac-point-evaluation.md)
- [The seminorm for a unit point mass](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-norms-for-atomic-measures/the-seminorm-for-a-unit-point-mass.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md): compare $\mathbb C$ with $\mathbb C^2$ when $\mu=\delta_0$.

## Expansion

Use the two branches to transport the domain as well as the operator. Check that $\nu_-(\{0\})=0$ and that $VJ$ is the diagonal map. For the distinction between the two target spaces, take $\mu=\delta_0$: evaluation at zero gives one scalar, whereas two copies of $L^2(\nu)$ give two.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=125), AMS Graduate Studies in Mathematics 157 (2014), §3.2, printed p. 113, (3.67) for the image (pushforward) measure and (3.70) for composition with the change of variable. The main result is derived here.
