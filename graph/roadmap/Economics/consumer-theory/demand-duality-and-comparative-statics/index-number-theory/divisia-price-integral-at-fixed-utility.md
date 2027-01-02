# Path independence of the Divisia price integral at fixed utility

Let $N\ge1$, let $X\subseteq\mathbb{R}^N$ be a consumption set, $u:X\to\mathbb{R}$ a utility function and $\bar u\in\mathbb{R}$ a utility level. Let $P\subseteq\mathbb{R}^N_{++}$ be an open set of price vectors with strictly positive coordinates, and let $h:P\to X$ be a continuous map such that, for every $p\in P$, the bundle $h(p)$ is a [Hicksian demand](../../shephard-s-lemma/is-hicksian-demand.md) at prices $p$ and target utility $\bar u$: $u(h(p))\ge\bar u$, and $p\cdot h(p)\le p\cdot y$ for every $y\in X$ with $u(y)\ge\bar u$. Let $e(p)=p\cdot h(p)$, which is the [least cost of reaching](../../expenditure-function/expenditure.md) $\bar u$ at prices $p$, and assume that $e(p)>0$ for every $p\in P$. For $n=1,\dots,N$ let

$$
s_n(p)=\frac{p_n\,h_n(p)}{e(p)}
$$

be the expenditure share of good $n$. Then for every continuous, piecewise continuously differentiable path $\gamma:[0,1]\to P$,

$$
\int_0^1\sum_{n=1}^N s_n(\gamma(\tau))\,\frac{d}{d\tau}\ln\gamma_n(\tau)\,d\tau=\ln e(\gamma(1))-\ln e(\gamma(0)).
$$

In particular, the integral depends only on the endpoints $\gamma(0)$ and $\gamma(1)$ of the path.

## Remarks

[Hulten Divisia path independence](hulten-divisia-path-independence.md) concerns the Divisia quantity index, whose logarithm is an integral along a path of quantities. Here the path is one of prices, and the utility level is fixed.

Differentiable Hicksian demand satisfies the continuity hypothesis.

## Expansion

For $p$ and $p'$ in $P$, both bundles $h(p)$ and $h(p')$ reach $\bar u$, whatever the prices, so $(p'-p)\cdot h(p')\le e(p')-e(p)\le(p'-p)\cdot h(p)$. As $h$ is continuous, $e$ is therefore differentiable, with gradient $h$ (Shephard's lemma), and this gradient is continuous. By the chain rule the integrand is the derivative of $\ln e(\gamma(\tau))$, except at finitely many $\tau$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Balk's book for the path independence of the Divisia price index under expenditure minimisation at fixed utility, compare the statement with it and give the place.

## Depends on

- [Hicksian (compensated) demand bundle](../../shephard-s-lemma/is-hicksian-demand.md)
- [Least cost of reaching a target utility](../../expenditure-function/expenditure.md)

## Proof depends on

- [Shephard's lemma in gradient form](../../shephard-s-lemma/has-fderiv-at-expenditure-eq-dot-l-of-is.md)

## Sources

- B. M. Balk, *Price and Quantity Index Numbers*, Cambridge University Press, 2008 (not read; unverified).
- [Hulten (1973), Divisia Index Numbers, Econometrica 41, 1017–1025](https://doi.org/10.2307/1914032) (not read; unverified).
