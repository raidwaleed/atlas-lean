# Mixed-norm sequence spaces: convolution and box integrals

Let $d\ge1$, $\alpha,\beta>0$ and $1\le p,q\le\infty$. For an array $c=(c_{k,n})_{k,n\in\mathbb Z^d}$ of complex numbers put

$$
\|c\|_{\ell^{p,q}}=\Bigl(\sum_{n\in\mathbb Z^d}\Bigl(\sum_{k\in\mathbb Z^d}|c_{k,n}|^p\Bigr)^{q/p}\Bigr)^{1/q}\in[0,\infty],
$$

with suprema when $p=\infty$ or $q=\infty$, and let $1/\infty=0$. Let $\ell^{p,q}$ be the space of the arrays with finite norm. For a measurable $F$ on $\mathbb R^{2d}=\mathbb R^d_x\times\mathbb R^d_\omega$ let $\|F\|_{L^{p,q}}$ be the mixed norm with the inner $L^p$ norm in $x$ and the outer $L^q$ norm in $\omega$, as on the page on [modulation spaces](modulation-spaces.md).

1. **Convolution.** If $a\in\ell^{1}(\mathbb Z^{2d})$ and $c\in\ell^{p,q}$, then for every $(k,n)$ the sum $(a*c)_{k,n}=\sum_{k',n'}a_{k',n'}c_{k-k',n-n'}$ converges absolutely, and $\|a*c\|_{\ell^{p,q}}\le\|a\|_{\ell^1}\|c\|_{\ell^{p,q}}$.
2. **Box integrals.** Let $F$ be measurable with $\|F\|_{L^{p,q}}<\infty$, let $Q_{k,n}=(\alpha k,\beta n)+[0,\alpha)^d\times[0,\beta)^d$ and $b_{k,n}=\int_{Q_{k,n}}|F|$. Then every $b_{k,n}$ is finite, and

    $$
    \|b\|_{\ell^{p,q}}\le\alpha^{d(1-1/p)}\beta^{d(1-1/q)}\|F\|_{L^{p,q}} .
    $$

## Depends on

- [Modulation spaces](modulation-spaces.md), for the mixed norm $L^{p,q}$

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Triangle inequality for the $L^p$ seminorm](../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for the box integrals
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md), for the countable subadditivity of the norm

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement and its proof are derived here.
