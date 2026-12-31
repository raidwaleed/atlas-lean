# Closed form of the Laplace transform of the coalescent time of the whole population

Let $T_\infty=\sum_{k\ge2}T_k$ be the [time to the most recent common ancestor of the whole population](time-to-the-most-recent-common-ancestor-of-the-w.md) in Kingman's coalescent, with independent $T_k\sim\operatorname{Exp}\binom k2$. Then for all real $s>-1$ with $s\ne0$

$$
\mathbb E\bigl[e^{-sT_\infty}\bigr]=\frac{2\pi s}{\cos\bigl(\frac\pi2\sqrt{1-8s}\bigr)},
$$

where for $s>\frac18$ the denominator is read as $\cosh\bigl(\frac\pi2\sqrt{8s-1}\bigr)$. The right-hand side tends to $1$ for $s\to0$ and to $\infty$ for $s\downarrow-1$, and

$$
\mathbb E\bigl[e^{-sT_\infty}\bigr]\sim4\pi s\,e^{-\pi\sqrt{2s}}\qquad(s\to\infty).
$$

## Depends on

- [Time to the most recent common ancestor of the whole population under Kingman’s coalescent](time-to-the-most-recent-common-ancestor-of-the-w.md)

## Proof depends on

- [Laplace transform of the time to the most recent common ancestor in Kingman's coalescent](tmrca-laplace-transform.md), for the transform as the limit of the partial products $\prod_{k=2}^K\binom k2/(\binom k2+s)$ when $s>-1$.
- [Finite sine products converge at every complex argument](../../../Analysis/sequences-and-series/trigonometric-and-harmonic-series/euler-s-infinite-product-for-the-sine/finite-sine-products-converge-at-every-complex-a.md), at the complex arguments $a$ and $2a$, for the odd-index product tending to $\cos(\pi a)$ when $\sin(\pi a)\ne0$.
- [The limit of the Wallis products](../../../Analysis/sequences-and-series/series-for-constants/wallis-product-for/the-limit-of-the-wallis-products.md), for $\prod_{m=2}^K4m(m-1)/(2m-1)^2\to\pi/4$.
- [Zeros of the complex sine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/zeros-of-the-complex-sine.md) and [Zeros of the complex cosine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/zeros-of-the-complex-cosine.md), for $\sin(\pi a)=0$ only at $a=0$ and $a=1$ in the range of $a$, and $\cos(\pi a)\ne0$ for $s\ne0$.
- Finite product manipulations, applied to partial products only: the split of $\prod_{j\le2K}$ into even and odd indices (plain text; Mathlib, `Finset.prod_filter_mul_prod_filter_not`), the removal of the factor $1-4a^2=8s$ for $m=1$, the telescoping product $\prod_{m=1}^K(2m-3)(2m+1)/(2m-1)^2=-(2K+1)/(2K-1)$ by induction on $K$, and the reindexing $D_K=W_{K-1}\cdot2K/(2(2K-1))$ of the Wallis products (plain text; Mathlib, `Finset.prod_range_succ`, `Finset.prod_Ico_eq_prod_range`).
- The identities $\sin2z=2\sin z\cos z$, $\cos(ix)=\cosh x$ and $\cosh x=(e^x+e^{-x})/2$ (plain text; Mathlib, `Complex.sin_two_mul`, `Complex.cos_mul_I`, `Real.cosh_eq`), and the limit of a quotient whose denominator has a nonzero limit (plain text; Mathlib, `Filter.Tendsto.div`).
- For the limit at $0$: the derivative of $s\mapsto\cos(\frac\pi2\sqrt{1-8s})$ at $0$ by the chain rule from the derivatives of the cosine and the square root, and the limit of difference quotients (plain text; Mathlib, `Real.hasDerivAt_cos`, `Real.hasDerivAt_sqrt`, `HasDerivAt.comp`, `hasDerivAt_iff_tendsto_slope_zero`).
- For the limit at $-1$: as $s\downarrow-1$, $\tfrac\pi2\sqrt{1-8s}$ decreases to $\tfrac{3\pi}2$ by continuity of the square root and the cosine, and stays in $(\tfrac\pi2,\tfrac{3\pi}2)$, where the cosine is negative (Mathlib, `Real.continuous_sqrt`, `Real.continuous_cos`, `Real.cos_neg_of_pi_div_two_lt_of_lt`); so the denominator tends to $0$ through negative values, so its reciprocal tends to $-\infty$, and the product with a numerator tending to $-2\pi<0$ tends to $+\infty$ (plain text; Mathlib, `Filter.Tendsto.inv_tendsto_nhdsLT_zero`, `Filter.Tendsto.neg_mul_atBot`).
- For the limit at $\infty$: $\sqrt{8s}+\sqrt{8s-1}\to\infty$, so its reciprocal tends to $0$; $e^{-2x}\to0$; and the exponential is continuous (plain text; Mathlib, `Real.tendsto_sqrt_atTop`, `Filter.Tendsto.inv_tendsto_atTop`, `Real.tendsto_exp_neg_atTop_nhds_zero`, `Real.continuous_exp`).

## Expansion

- Formalize the statement. The density of $T_\infty$ as a series of residues is left aside.

## Sources

- The statement and its proof are derived here.
