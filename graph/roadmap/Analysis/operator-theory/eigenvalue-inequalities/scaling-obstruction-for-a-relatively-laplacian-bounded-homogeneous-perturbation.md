# Scaling obstruction for a relatively Laplacian-bounded homogeneous perturbation

Let $n\ge 1$ be an integer. On complex $L^2(\mathbb R^n,dx)$ let $H_0=-\Delta$ with domain $D=H^2(\mathbb R^n)$ and put $(U_s u)(x)=e^{-ns/2}u(e^{-s}x)$. Let $V$ be a symmetric linear operator on $D$. Fix finite $c,d\ge 0$ and a real $\alpha\ne 0$. Assume that for every $u\in D$ and every $s\in\mathbb R$,

$$
\|Vu\|_2\le c\|H_0u\|_2+d\|u\|_2,\qquad U_{-s}VU_s u=e^{-\alpha s}Vu.
$$

The dilations are unitary, with $U_s f\to f$ in norm as $s\to 0$ for every $f\in L^2(\mathbb R^n)$. For every real $s$ they satisfy

$$
U_sD=D,\qquad H_0U_s u=e^{-2s}U_sH_0u\quad(u\in D).
$$

If $\alpha < 0$ or $\alpha > 2$, then $Vu=0$ for every $u\in D$. This requires no smallness condition on $c$.

## Depends on

- [Normalized spatial dilation](../../../Physics/atomic-and-quantum-physics/dilations-and-the-hydrogen-virial-identity/normalized-spatial-dilation.md)
- [Fourier realization of the negative Laplacian](../integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md): the free operator on its Sobolev domain.
- [Symmetric operator](../symmetric-and-closed-unbounded-operators/symmetric-operator.md)
- [Relative operator bound](../compact-and-fredholm/compact-operators/relative-bounds-and-compact-resolvent-products/relative-operator-bound.md)
- [Normed vector space](../../banach-spaces/normed-spaces/normed-space.md)
- [Strongly continuous unitary representation](../../operator-algebras/c-star-dynamical-systems/covariant-representation/strongly-continuous-unitary-representati.md): norm continuity of the dilation orbits.

## Proof depends on

- [The unitary dilation group and its generator](../../../Physics/atomic-and-quantum-physics/dilations-and-the-hydrogen-virial-identity/the-unitary-dilation-group-and-its-generator.md): unitarity and strong continuity only.
- [Dilation of the free Laplacian on its Sobolev domain](../../../Physics/atomic-and-quantum-physics/dilations-and-the-hydrogen-virial-identity/free-scaling-on-the-sobolev-domain.md): invariance of $D$ and the free scaling law.
- [Decaying exponential tends to zero](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md): decay of both coefficients in the rescaled relative bound.
- [Angular-frequency Fourier transform in square mean](../../harmonic-analysis/modulation-spaces-and-uncertainty/angular-frequency-fourier-transform-in-square-mean.md): the convention for the Fourier dilation formula $\widehat{U_s u}(\xi)=e^{ns/2}\widehat u(e^s\xi)$.
- [$L^2$ Fourier transforms as limits of integrals over balls](../../harmonic-analysis/time-frequency-representations/l2-fourier-transforms-as-limits-of-integrals-over-balls.md): identification with the integral on $L^1\cap L^2$ in the same normalization.
- [Change of variables on an injective differentiable image](../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the dilation Jacobian in the norm and Fourier integral.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): norm convergence on continuous compactly supported functions.
- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): extension of strong continuity to $L^2$.

## Sources

- For the dilation and scaling conventions: Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=273), AMS Graduate Studies in Mathematics 157 (2014), §10.2, (10.8)–(10.13) and Theorem 10.4, p. 259, and Problem 10.1, p. 261 (not read; unverified).

The restriction on the scaling exponent of a nonzero perturbation is derived here.
