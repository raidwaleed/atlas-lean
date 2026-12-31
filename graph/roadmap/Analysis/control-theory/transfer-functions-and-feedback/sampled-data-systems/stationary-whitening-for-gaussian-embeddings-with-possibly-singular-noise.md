# Stationary whitening for Gaussian embeddings with possibly singular noise

Let $A,D$ be real $2\times2$ matrices with $D=D^\top\succeq0$. Consider the forward equation

$$
\partial_t u=-\nabla\!\cdot(Ay\,u)+\tfrac12\sum_{i,j=1}^2 D_{ij}\partial_i\partial_j u
\qquad (y\in\mathbb R^2).
$$

The instantaneous covariance is $D$, not $D/2$. A solution from $x\in\mathbb R^2$ is a
weakly continuous family of probability measures $(\mu_t)_{t\ge0}$ with $\mu_0=\delta_x$
and $\int |y|^2\,d\mu_t(y)$ bounded on every bounded time interval. It must satisfy, for
every $f\in C_c^\infty(\mathbb R^2)$ and $t\ge0$,

$$
\int f\,d\mu_t=f(x)+\int_0^t\!\int
\left((Ay)\cdot\nabla f(y)+\tfrac12\sum_{i,j=1}^2D_{ij}\partial_i\partial_j f(y)\right)
\,d\mu_s(y)\,ds.
$$

For every such $A,D,x$ there is exactly one solution. Its time-$t$ transition is

$$
\mu_t=N(e^{tA}x,V_t),\qquad V_t=\int_0^t e^{sA}D e^{sA^\top}\,ds.
$$

Here $N(m,V)$ denotes the Gaussian law of mean $m$ and covariance $V$, including singular $V$.

Now fix a real $2\times2$ matrix $B$ of spectral radius less than one and a real symmetric
positive definite matrix $Q$ of the same size. An embedding is a pair $(A,D)$ as above
whose time-one transition is $N(Bx,Q)$ for every labeled starting point $x$. Different noise
square roots of the same $D$ do not give different embeddings. Neither symmetry of $A$ nor
normality of $B$ is required.

The stationary covariance series converges to a positive definite matrix $S$. Using its
positive definite square root, set

$$
S=\sum_{j=0}^\infty B^j Q(B^\top)^j,\qquad C=S^{-1/2}BS^{1/2}.
$$

Then $I-CC^\top$ is positive definite. Embeddings correspond bijectively to real matrices
$L$ with $e^L=C$ and $L+L^\top\preceq0$, by

$$
A=S^{1/2}LS^{-1/2},\qquad
D=S^{1/2}[-(L+L^\top)]S^{1/2}=-AS-SA^\top.
$$

Here $I$ is the identity and $X\preceq Y$ means that $Y-X$ is positive semidefinite.
Every embedding has $V_t$ positive definite and a strictly positive Lebesgue density from
every $x$ at every $t>0$, even for rank-one $D$. If the transitions from all labeled points
are also specified at a positive irrational time $\tau$, at most one embedding matches both times.

## Depends on

- [Multivariate normal distribution](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Exponential of a complex square matrix](../../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)
- [Positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Square root by the continuous functional calculus](../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/sqrt.md)

## Proof depends on

- [Characteristic function of a measure](../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Characteristic functions determine finite measures](../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md)
- [Char Fun eq of is Gaussian](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/char-fun-eq-of-is-gaussian.md)
- [Eq multivariate Gaussian of char Fun eq](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/eq-multivariate-gaussian-of-char-fun-eq.md)
- [Lévy's continuity theorem](../../../../Probability/characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Monomial bounds for the Fourier transform of a Schwartz function](../../../harmonic-analysis/continuous-character-fourier-integrals/monomial-bounds-for-fourier-transforms-of-schwartz-functions.md)
- [Fourier inversion formula](../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Exponential curves are one-parameter groups](../../../ordinary-differential-equations/one-parameter-groups-of-matrices/is-one-parameter-group-exp-smul.md)
- [The flow of a bounded linear operator solves the linear equation](../../../ordinary-differential-equations/one-parameter-groups-of-matrices/has-deriv-at-linear-flow.md)
- [The Stein equation: series solution and uniqueness](../../../ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/stein-equation-series-solution-and-uniqueness.md)
- [A map to a smaller finite set has a collision](../../../../Combinatorics/elementary-enumeration/pigeonhole-principle/a-map-to-a-smaller-finite-set-has-a-collision.md), for integer combinations of the two sampling times near zero
- [The multivariate Gaussian density](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Expansion

Separate uniqueness in the weak class from the covariance calculation in stationary
coordinates. Treat positivity of the integrated covariance and identification from two
sampling times separately.

## Related topics

- [Gaussian law of the solution of a linear stochastic differential equation](../../../../Probability/stochastic-calculus/multidimensional-ornstein-uhlenbeck-process/gaussian-law-of-the-solution-of-a-linear-stochastic-differential-equation.md)
- [Stationary law of a linear stochastic differential equation and the Lyapunov equation](../../../../Probability/stochastic-calculus/multidimensional-ornstein-uhlenbeck-process/stationary-law-of-a-linear-stochastic-differential-equation-and-the-lyapunov-equation.md)
- [Stability is preserved by exact sampling](sampled-stability-of-linear-systems.md)
- [Discrete Lyapunov equation for convergent matrices](../../../ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/discrete-lyapunov-equation.md)

## Sources

The weak transition law, embedding criterion and uniqueness from two sampling times are
derived here using the linked definitions and results.
