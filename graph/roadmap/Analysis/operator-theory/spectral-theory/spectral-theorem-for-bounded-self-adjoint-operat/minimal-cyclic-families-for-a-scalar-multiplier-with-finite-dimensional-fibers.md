# Minimal cyclic families for a scalar multiplier with finite-dimensional fibers

For an integer $d\ge1$, let $H_d=L^2((0,1),ds;\mathbb C^d)$ with Lebesgue measure and the usual Euclidean norm on $\mathbb C^d$. Let $M_s$ act on $H_d$ by $(M_s h)(s)=s h(s)$.

For a bounded self-adjoint operator $T$ on a complex Hilbert space, the cyclic subspace of a vector $g$ is the norm closure

$$
\mathcal C_T(g)=\overline{\{b(T)g:b:\mathbb R\to\mathbb C\text{ bounded and Borel}\}}.
$$

The spectral multiplicity of $T$ is the minimum number of mutually orthogonal cyclic subspaces whose closed sum is the whole Hilbert space.

For every $g\in H_d$,

$$
\mathcal C_{M_s}(g)=\{h\in H_d:h(s)\in\operatorname{span}_{\mathbb C}\{g(s)\}
\text{ for almost every }s\in(0,1)\}.
$$

In particular, $h$ must vanish almost everywhere on the set where $g$ vanishes. The minimum number of cyclic subspaces with dense sum is $d$, even without requiring orthogonality. The $d$ constant coordinate unit vectors generate mutually orthogonal cyclic subspaces attaining this minimum.

Consequently, multiplication by $1/(1+x^2)$ on complex $L^2(\mathbb R,dx)$ has spectral multiplicity two. It has no cyclic vector.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Inner product on a finite Euclidean sum](../../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [Multiplication operator on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [Spectral integration against a projection-valued measure](../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Spectral basis of a projection-valued measure](spectral-basis-size-in-two-dimensions/spectral-basis.md)
- [Spectral multiplicity of a projection-valued measure](spectral-basis-size-in-two-dimensions/spectral-multiplicity.md)

## Proof depends on

- [Spectral projections of a real Borel multiplier](../spectrum-of-self-adjoint-operators/spectral-projections-of-a-real-multiplier.md): on each coordinate with Lebesgue measure restricted to $(0,1)$.
- [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)
- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [A measurable representative with values in a prescribed set](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-representative-with-prescribed-range.md)
- [Dominated convergence for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [A unitary reciprocal-quadratic transform with explicit spectral densities](a-unitary-reciprocal-quadratic-transform-with-explicit-spectral-densities.md): for the application to the operator on the real line.

## Sources

The cyclic subspace description, the minimum and its application are derived here.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=131), AMS Graduate Studies in Mathematics 157 (2014), pp. 106–107 for spectral multiplicity and §3.3, Problem 3.20, printed p. 119, for the reciprocal quadratic multiplier (not read; unverified).
