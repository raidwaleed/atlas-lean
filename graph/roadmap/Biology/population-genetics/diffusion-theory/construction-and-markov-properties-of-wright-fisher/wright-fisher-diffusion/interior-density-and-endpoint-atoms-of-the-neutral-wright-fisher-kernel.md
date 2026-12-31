# Interior density and endpoint atoms of the neutral Wright–Fisher kernel

Let $K_t$ be the canonical neutral Wright–Fisher kernel
on $[0,1]$, and let $p_t(x,y)$ be the
uniformly convergent Gegenbauer series.
For $t>0$ and $x\in[0,1]$, define
$a_1(t,x)=x-\int_0^1y p_t(x,y)\,dy$ and
$a_0(t,x)=1-x-\int_0^1(1-y)p_t(x,y)\,dy$.
Then, as finite Borel measures on $[0,1]$,

$$
K_t(x,dy)=p_t(x,y)\mathbf1_{(0,1)}(y)\,dy
+a_0(t,x)\delta_0(dy)+a_1(t,x)\delta_1(dy).
$$

In particular the two atom masses are nonnegative, the displayed measure
has total mass one, and the continuous series is nonnegative pointwise
for $y\in[0,1]$. At $x=0,1$ the series vanishes and the kernel is the
corresponding endpoint point mass.
The density tends to zero uniformly in $x,y$ as $t\to\infty$; the atom
masses tend uniformly to $1-x$ and $x$, respectively.
This is a kernel-level identification. A pathwise killed-diffusion or
boundary-hitting-time interpretation is not asserted by this page alone.

## Depends on

- [Transition kernel of the neutral Wright–Fisher diffusion](../wright-fisher-semigroup-and-moment-duality/wf-transition-kernel.md)
- [Convergence and PDEs of the neutral Gegenbauer series](kimura-1955-eigen-series-convergence-and-pde-for.md)

## Proof depends on

- [Gegenbauer eigenfunctions of the neutral generator without mutation](../../wright-fisher-diffusion-with-mutation/gegenbauer-eigenfunctions-without-mutation.md)
- [Moment duality with Kingman's coalescent](generator-pow.md)
- [Mutation generator without mutation is the neutral generator](../../wright-fisher-diffusion-with-mutation/mutation-generator-zero-zero.md)
- [Neutral Wright–Fisher diffusion semigroup](../wright-fisher-semigroup-and-moment-duality/wf-semigroup.md)
- [Polynomial semigroup dynamics](../wright-fisher-semigroup-and-moment-duality/has-deriv-at-wf-semigroup-to-continuous.md)
- [Strong continuity of the Wright–Fisher diffusion semigroup](../wright-fisher-semigroup-and-moment-duality/tendsto-wf-semigroup-nhds-ge-zero.md)
- [Wright–Fisher transition kernel represents the semigroup](../wright-fisher-semigroup-and-moment-duality/integral-wf-transition-kernel.md)
- [Compactly supported measures are determined by their moments](../../../../../Analysis/harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/ext-of-forall-integral-pow-eq-of-compl-i.md)
- [Orthonormal normalization of shifted Jacobi polynomials](../transition-densities-of-wright-fisher-diffusions/jacobi-and-gegenbauer-polynomials-on-0-1.md): orthogonality and the squared norms for the weight $y(1-y)$.
- [The factor theorem for a linear polynomial](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/factor-theorem.md): factor the polynomial left after subtracting its affine interpolant at zero and one.
- [Jordan decomposition of a finite signed measure](../../../../../MeasureTheory/signed-vector-measures/jordan-decomposition-of-signed-measures/to-signed-measure-to-jordan-decomposition.md): separate the positive and negative parts before using moment determinacy.
- [Inclusion of a measurable subset is a measurable embedding](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/inclusion-of-a-measurable-subset-is-a-measurable-embedding.md): the Borel inclusion $[0,1]\hookrightarrow\mathbb R$ when comparing the two positive measures.

## Expansion

- For $g(y)=y(1-y)$ and $C_i(y)=C_{i-1}^{(3/2)}(1-2y)$, derive the semigroup action on $gC_i$ from the generator eigenvalue $-i(i+1)/2$. Use strong continuity at zero to determine the constant of integration. Also check the constant and coordinate functions.
- Write a polynomial as its affine interpolant at the endpoints plus $gq$. Expand $q$ in the $C_i$, checking the degree and normalization. Justify integration against the uniformly convergent series at fixed positive time and match the kernel on every polynomial.
- Treat the candidate on the right as a finite signed measure $\nu$ until positivity is proved. Verify its mass and first moment. Push $K_t(x,\cdot)+\nu^-$ and $\nu^+$ to the real line, check their support and moments, and recover equality on the interval using the measurable embedding.
- Deduce the signs of the two atoms and use continuity to obtain pointwise nonnegativity of the density, including at the endpoints. Check the kernels started at the endpoints and the uniform limits from the large-time series estimate. Identify $\int_0^1 p_t(x,y)\,dy$ with the mass of $(0,1)$, keeping any pathwise survival interpretation separate.

## Sources

- [M. Kimura, *Solution of a process of random genetic drift with a continuous model*, Proceedings of the National Academy of Sciences USA 41 (1955), pp. 144–150][kimura1955solution] (not read; unverified). This is the historical reference for the series. The kernel identification is derived here from the linked inputs.
- Mathlib, [`MeasurableEmbedding.map_injective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Map.lean#L286-L290), for recovering measures from their images under a measurable embedding.

[kimura1955solution]: https://doi.org/10.1073/pnas.41.3.144
