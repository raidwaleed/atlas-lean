# Odd mode inversion of interval heat content

Let $\Omega\subseteq\mathbb R$ be open with finite length $L>0$. Its components are finitely or countably
many bounded open intervals of lengths $\ell_j>0$, repeated with multiplicity, with $\sum_j\ell_j=L$.
Use a known common diffusivity $\kappa>0$ and set $b=\pi^2\kappa$.

On each interval let $u$ be the Dirichlet heat evolution $u_t=\kappa u_{xx}$ with both endpoints held at
zero for $t>0$ and initial temperature one in $L^2$. No endpoint compatibility at time zero is required.
In the local coordinate $0\lt x\lt\ell$ on an interval of length $\ell$, the mode
$\sqrt{2/\ell}\sin(k\pi x/\ell)$ for each integer $k\ge1$ evolves by the factor $e^{-bk^2t/\ell^2}$.
The measured heat content $H(t)=\int_\Omega u(t,x)\,dx$ is neither the heat trace nor the heat retained
under free diffusion across gaps.

Write $\mu$ for the arithmetic Möbius function. For $t>0$ let $S(t)=\sum_j\ell_j e^{-bt/\ell_j^2}$.
Then the following absolutely convergent sums over positive odd integers are inverse formulas:

$$
H(t)=\frac{8}{\pi^2}\sum_{k\ \mathrm{odd}}\frac{S(k^2t)}{k^2},\qquad
S(t)=\frac{\pi^2}{8}\sum_{k\ \mathrm{odd}}\frac{\mu(k)}{k^2}H(k^2t).
$$

Both functions tend to $L$ as $t\downarrow0$. The exact record $H$ determines the finite measure

$$
\nu=\sum_j\ell_j\,\delta_{b/\ell_j^2},
$$

where $\delta_y$ denotes unit mass at $y$. For each $\ell>0$ the multiplicity of $\ell$ is
$\nu(\{b/\ell^2\})/\ell$. This applies even if odd harmonics of different components have coincident rates.
Two such sets give the same heat content for every positive time exactly when their multisets of lengths agree.
The record does not encode positions, gaps, or the ordering of the components.

## Depends on

- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), for $p=2$
- [Sine basis functions on $[0,1]$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md), rescaled on each interval
- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)

## Proof depends on

- [Sine series for a bar with cold ends](../../../../Physics/thermodynamics-and-heat-transfer/transient-conduction-in-a-finite-bar/sine-series-for-a-bar-with-cold-ends.md), with initial datum one on each component
- [The sine Hilbert basis of $L^2([0,1])$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Second derivative of a Dirichlet sine eigenfunction](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md)
- [Parseval’s identity for a Hilbert basis](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), for absolute spatial integrability
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Möbius inversion formula for divisor sums](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)
- [Dominated convergence theorem](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-transforms-at-the-nonnegative-integers/laplace-values-at-integers-determine-finite-measures.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219),
  University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, recorded access 11 December 2026),
  §6.1.1, (6.1.1)–(6.1.9), printed pp. 209–210 (not read; unverified), for the Dirichlet heat problem and sine series on one interval.
- The odd mode inversion and the recovery of lengths with multiplicity are derived here.
