# Boundary limits of the endpoint integrals for integrable boundary data

Let $k>0$ and $\sigma<T$, let $p,q\colon[\sigma,T]\to\mathbb R$ be Lebesgue integrable, and let $G_D,G_N$ be the [reflected heat kernels](reflected-heat-kernels-on-the-positive-half-line.md). For $x>0$ and $\sigma<t\le T$ the integrals

$$
P(x,t)=k\int_\sigma^t\partial_yG_D(x,0,t-\tau)\,p(\tau)\,d\tau,\qquad
Q(x,t)=-k\int_\sigma^tG_N(x,0,t-\tau)\,q(\tau)\,d\tau
$$

converge absolutely.

1. $P$ and $Q$ have continuous derivatives in $t$ and of all orders in $x$ and satisfy $w_t=kw_{xx}$ for $x>0$, $\sigma<t\le T$, where the derivative in $t$ at $t=T$ is taken from the left.
2. Let $t\in(\sigma,T]$. If $\frac1\delta\int_{t-\delta}^{t}|p(\tau)-p(t)|\,d\tau\to0$ as $\delta\downarrow0$, then $P(x,t)\to p(t)$ as $x\downarrow0$. If $\frac1\delta\int_{t-\delta}^{t}|q(\tau)-q(t)|\,d\tau\to0$ as $\delta\downarrow0$, then $\partial_xQ(x,t)\to q(t)$ as $x\downarrow0$.
3. In particular $P(x,t)\to p(t)$ and $\partial_xQ(x,t)\to q(t)$ as $x\downarrow0$ for [almost every](../../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md) $t\in(\sigma,T)$.

The conditions in item 2 only involve values of $p$ and $q$ before the time $t$. Unlike for continuous data, $Q$ need not extend continuously to $x=0$: the integral $-k\int_\sigma^tG_N(0,0,t-\tau)\,q(\tau)\,d\tau$ can diverge.

## Depends on

- [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md)
- [Lebesgue integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Oriented interval integral](../../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Almost everywhere](../../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Boundary values and masses of the reflected kernels](boundary-values-and-masses-of-the-reflected-kernels.md), for the heat equation satisfied by the kernels in the observation variable
- [First spatial derivative of the heat kernel](../../one-dimensional-heat-kernel-derivatives-and-domi/heat-kernel-dx.md)
- [The Dirichlet kernel formula for constant data on a half-line](dirichlet-formula-for-constant-data.md), for the mass of the common density of the two boundary kernels in the elapsed time
- [Parameter derivative of an integral under a dominated derivative](../../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for the continuity of the derivatives in item 1
- [Tonelli's theorem for iterated integrals](../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for the layer-cake bound in item 2
- [Almost every point is a Lebesgue point, for doubling measures](../../../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-points-almost-everywhere/ae-tendsto-average-norm-sub.md), for item 3

## Expansion

A good expansion gives a page to the convergence at one-sided Lebesgue points of convolution with a probability density in the elapsed time whose dilates concentrate at $0$ and that is dominated by an integrable nonincreasing function.

## Sources

- ATLAS, [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md), for the definition of the kernels only. The statement and its proof are derived here.
