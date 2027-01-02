# Time integrals along adapted right-continuous metric-space paths

Let $E$ be a metric space with its Borel $\sigma$-algebra. On a filtered probability space
$(\Omega,\mathcal F,(\mathcal F_t)_{t\ge 0},\mathbb P)$ let $X$ be an adapted $E$-valued
process with every path right-continuous. For every $t\ge 0$ the map
$(s,\omega)\mapsto X_s(\omega)$ on $[0,t]\times\Omega$ is measurable for
$\mathcal B([0,t])\otimes\mathcal F_t$.

For each bounded Borel function $g:E\to\mathbb R$ the Lebesgue integral

$$
I_t(\omega)=\int_0^t g(X_u(\omega))\,du
$$

exists for every $\omega$, and $I_t$ is $\mathcal F_t$-measurable. With
$M=\sup_{x\in E}|g(x)|$, for all $s,t\ge 0$ and every path,

$$
I_0=0,\qquad |I_t-I_s|\le M|t-s|,\qquad |I_t|\le Mt.
$$

In particular the integral paths are continuous. This includes continuous and càdlàg paths.

## Proof sketch

For the joint measurability, approximate the path by step functions from the right. For $t>0$,
$n\ge 1$ and $0\le k < n$ put $X^{(n)}_s=X_{(k+1)t/n}$ on $kt/n\le s < (k+1)t/n$, and
$X^{(n)}_t=X_t$. Each of these values is $\mathcal F_t$-measurable, because $X$ is adapted, so
$(s,\omega)\mapsto X^{(n)}_s(\omega)$ is measurable for $\mathcal B([0,t])\otimes\mathcal F_t$.
The time $(k+1)t/n$ lies in $(s,s+t/n]$, so $X^{(n)}_s\to X_s$ as $n\to\infty$ by
right-continuity, and a pointwise limit of measurable maps into a metric space is measurable.
For $t=0$ the map is $X_0$.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Measurability of a parameter-dependent kernel integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measurable-kernel-integral.md)
- [Adapted time Integral](../../stochastic-calculus/ordinary-integrals-of-progressive-processes/adapted-time-integral.md)

## Expansion

Separate joint measurability up to a fixed time from pathwise integrability and the
increment bound. At a jump, the direction of time approximation matters.

## Sources

The joint measurability and pathwise integral bounds in this form are derived here.
