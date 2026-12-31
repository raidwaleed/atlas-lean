# Heat readings on one line determine the reflection-even part

Let $\mu$ be a finite real signed Borel measure on $\mathbb R^2$ and let

$$u_\mu(x,t)=(4\pi t)^{-1}\int_{\mathbb R^2}e^{-|x-y|^2/(4t)}\,d\mu(y),\qquad x\in\mathbb R^2,\ t>0,$$

be its Gaussian heat evolution with diffusivity one. Fix $s_0,h>0$ and the times $t_n=1/[4(s_0+nh)]$, $n=0,1,\ldots$. Let $L\subset\mathbb R^2$ be a line, $R_L$ the reflection in $L$ and $P_L\mu=(\mu+(R_L)_*\mu)/2$. For each $n$ let $E_n\subseteq L$ be a set of points of $L$ with an accumulation point in $L$; the sets may vary with $n$.

For finite real signed Borel measures $\mu$ and $\mu'$, the following are equivalent:

1. $u_\mu(x,t_n)=u_{\mu'}(x,t_n)$ for every $n\ge0$ and every $x\in E_n$;
2. $P_L\mu=P_L\mu'$, that is, $(R_L)_*(\mu-\mu')=-(\mu-\mu')$.

So the readings on $L$ at the times $t_n$ determine precisely $P_L\mu$. No bounded support or spatial moments are required.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md)

## Proof depends on

- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md)
- [Morera's theorem](../../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/morera-theorem.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Differences of finite measures are determined by their Fourier transforms](../../../../../MeasureTheory/measures/signed-measure-fourier-uniqueness/to-signed-measure-sub-eq-of-char-fun-sub.md)
- [Hausdorff moment determinacy on [0, 1]](../../../../harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/measure-eq-of-forall-integral-pow-eq.md)
- [Rectangle uniqueness for measures on $\mathbb{R}^d$](../../../../../MeasureTheory/measures/uniqueness-of-measures-on-euclidean-space/eq-of-forall-ioc-eq.md)

## Expansion

The result is derived here. A good expansion states it in Lean on the heat kernel's page, or adds a published source for it.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=121), University of Toronto APM346, snapshot of 7 June 2021, §3.2.4, (3.2.20), (3.2.22) and (3.2.24), printed pp. 111–112 (not read; unverified), for forward planar heat convolution and the whole-space Gaussian kernel.

The result is derived here.
