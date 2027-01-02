# Exact counting constant from the small time heat deficit

Let $\Omega\subseteq\mathbb R$ be open with finite length $L>0$ and component lengths $\ell_j$ repeated
with multiplicity. Use its [Dirichlet heat content](odd-mode-inversion-of-interval-heat-content.md) $H(t)$:
initial temperature one in $L^2$, zero temperature at both ends of each interval for $t>0$, and a known
common diffusivity $\kappa>0$. Put $b=\pi^2\kappa$.

For $x>0$ count lengths **strictly greater** than $x$ by $N(x)=\#\{j:\ell_j>x\}$.
For $\epsilon>0$ write $V(\epsilon)$ for the length of the inner boundary layer

$$
\{y\in\Omega:\operatorname{dist}(y,\mathbb R\setminus\Omega)\lt\epsilon\}.
$$

Fix $0\lt D\lt1$, put $\alpha=(1-D)/2$, and write $Z_o(s)=\sum_{k\ge1,\ k\ \mathrm{odd}} k^{-s}$ for $s>1$.
Use Euler's gamma function $\Gamma$. For each $A>0$ the following three asymptotics are equivalent:

$$
\begin{aligned}
N(x)&\sim A x^{-D} &&(x\downarrow0),\\
V(\epsilon)&\sim \frac{A}{1-D}(2\epsilon)^{1-D} &&(\epsilon\downarrow0),\\
L-H(t)&\sim A\,\frac{8}{\pi^2}Z_o(1+D)\,\Gamma(1-\alpha)\,b^\alpha\frac{D}{1-D}\,t^\alpha &&(t\downarrow0).
\end{aligned}
$$

Here $f\sim g$ means that $f/g$ tends to one. The equivalence specifies the positive leading coefficient,
not just the logarithmic decay exponent. It requires no spacing assumption on the component lengths.

## Depends on

- [Odd mode inversion of interval heat content](odd-mode-inversion-of-interval-heat-content.md), for the interval model and heat content
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md), for the boundary layer
- [Euler gamma function of a complex variable](../../../special-functions/gamma-function/euler-gamma-function/complex-gamma.md), at positive real arguments

## Proof depends on

- [Odd mode inversion of interval heat content](odd-mode-inversion-of-interval-heat-content.md), for both odd dilation formulas and the weighted rate measure
- [Integrating a countable sum of nonnegative functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md)
- [Karamata's Tauberian theorem](../../../../Probability/infinite-divisibility-regular-variation/karamata-theory/karamata-tauberian-theorem.md), for the integral of the rate tail
- [Recurrence of the gamma function](../../../special-functions/gamma-function/gamma-function-recurrence.md)
- [Uniform polynomial approximation on a closed interval](../../../approximation-theory/polynomial-approximation-and-interpolation/weierstrass-approximation-theorem/uniform-polynomial-approximation-on-a-closed-int.md), for the power-law Tauberian argument
- [Reciprocal real powers on the natural numbers](../../../sequences-and-series/convergence/convergence-tests/the-threshold-for-convergence-of-a-p-series/reciprocal-real-powers-on-the-natural-numbers.md)
- [Möbius inversion formula for divisor sums](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)
- [Dominated convergence theorem](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219),
  University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, recorded access 11 December 2026),
  §6.1.1, (6.1.1)–(6.1.9), printed pp. 209–210 (not read; unverified), for the Dirichlet heat problem and sine series on one interval.
- The equivalence of the counting, boundary-layer, and heat-deficit asymptotics with these constants is derived here.
