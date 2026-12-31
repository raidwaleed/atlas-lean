# Summed local suprema of a convolution

Let $m\ge1$ and $Q=[0,1]^m$. For a function $H\colon\mathbb R^m\to[0,\infty)$ put

$$
\sigma(H)=\sum_{k\in\mathbb Z^m}\ \sup_{z\in k+Q}H(z)\in[0,\infty].
$$

Let $K\colon\mathbb R^m\to[0,\infty)$ be integrable, and let $H\colon\mathbb R^m\to[0,\infty)$ be continuous with $\sigma(H)<\infty$. Then $(K*H)(z)=\int_{\mathbb R^m}K(w)H(z-w)\,dw$ is finite for every $z\in\mathbb R^m$, and

$$
\sigma(K*H)\le2^m\,\|K\|_{L^1}\,\sigma(H).
$$

## Depends on

None.

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for a sum and an integral

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- K. Gröchenig, [*Foundations of Time-Frequency Analysis*](https://doi.org/10.1007/978-1-4612-0003-1), Birkhäuser Boston, 2001, Chapter 12, §12.1 (not read; unverified), as background, for the use of local suprema.

The statement in this form and its proof are derived here.
