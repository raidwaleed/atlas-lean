# Periodic primitives and vanishing mean

Let $n\ge0$ and let $h:\mathbb R\to\mathbb R^n$ be smooth, that is [$C^\infty$ on $\mathbb R$](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md), and [$2\pi$-periodic](../../../../Algebra/algebraic-identities/functions-with-a-period/statement.md). A differentiable $2\pi$-periodic function $u:\mathbb R\to\mathbb R^n$ with [derivative](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md) $u'(t)=h(t)$ for all real $t$ exists if and only if

$$
\frac{1}{2\pi}\int_0^{2\pi}h(t)\,dt=0.
$$

Here $\mathbb R^n$ is the [Euclidean space](../../../function-spaces/sobolev-embedding-theorem/e.md) of dimension $n$ and the integral is the [oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) of $h$ from $0$ to $2\pi$. The left-hand side is the vector whose coordinates are the [means over one period](../../dependence-on-initial-data/period-mean.md) $2\pi$ of the coordinates of $h$.

## Proof sketch

If $u$ is such a function, the [integral of its derivative](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) over $[0,2\pi]$ gives $\int_0^{2\pi}h(t)\,dt=u(2\pi)-u(0)=0$. Conversely, if this integral vanishes, put $u(t)=\int_0^t h(s)\,ds$. Since $h$ is continuous, the [derivative of an interval integral at its upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md) gives $u'(t)=h(t)$ for every real $t$, so $u$ is differentiable. Since $h$ is $2\pi$-periodic, $u(t+2\pi)-u(t)=\int_t^{t+2\pi}h(s)\,ds=\int_0^{2\pi}h(s)\,ds=0$.

## Sources

- John K. Hunter, [*Lecture Notes on Asymptotics*](https://www.math.ucdavis.edu/~hunter/asymptotics/ch6.pdf#page=11), University of California, Davis, Spring 2004, Chapter 5, §5.3, Proposition 5.4, p. 82.
