# The Bergman projection of the unit disc is bounded on $L^p$ for $1 < p < \infty$

Let $\mathbb D$ be the [open unit disc](disc.md), and let $A_0$ be the measure $\frac1\pi\,dA$ on $\mathbb D$, where $dA$ is Lebesgue area measure. Let $1 < p < \infty$. For a complex-valued function $f\in L^p(\mathbb D,A_0)$ and $z\in\mathbb D$ put

$$
Pf(z)=\int_{\mathbb D}\frac{f(w)}{(1-z\bar w)^2}\,dA_0(w).
$$

This integral converges absolutely for every $z\in\mathbb D$, the function $Pf$ is holomorphic on $\mathbb D$, and

$$
\|Pf\|_{L^p(\mathbb D,A_0)}\le\frac{p^2}{p-1}\,\|f\|_{L^p(\mathbb D,A_0)}.
$$

Moreover $Pf=f$ for every $f$ in the [Bergman space $A^p$](weighted-bergman-space.md) of the disc. So $P$ is a bounded linear projection of $L^p(\mathbb D,A_0)$ onto $A^p$.

## Remarks

For $p=2$ the operator $P$ is the orthogonal projection of $L^2(\mathbb D,A_0)$ onto $A^2$. This is not part of the statement.

## Expansion

*An integral.* Let $0 < s < 1$ and $z\in\mathbb D$. For $0\le\varrho < 1$ the mean of $|1-z\varrho e^{-i\theta}|^{-2}$ over $\theta$ is $\sum_{n\ge0}|z|^{2n}\varrho^{2n}=(1-|z|^2\varrho^2)^{-1}$. In polar coordinates, with $t=\varrho^2$ and then $u=1-t$ and $x=|z|^2$,

$$
\int_{\mathbb D}\frac{(1-|w|^2)^{-s}}{|1-z\bar w|^2}\,dA_0(w)=\int_0^1\frac{u^{-s}}{1-x+xu}\,du\le\int_0^{1-x}\frac{u^{-s}}{1-x}\,du+\int_{1-x}^1u^{-s-1}\,du\le\frac{(1-|z|^2)^{-s}}{s(1-s)},
$$

where $1-x+xu\ge\max(1-x,u)$ was used.

*The bound.* Let $q=p/(p-1)$ and $h(w)=(1-|w|^2)^{-1/(pq)}$, and write $K(z,w)=|1-z\bar w|^{-2}$. The integral above, with $s=1/p$ and with $s=1/q$, gives

$$
\int_{\mathbb D}K(z,w)\,h(w)^q\,dA_0(w)\le pq\,h(z)^q,\qquad\int_{\mathbb D}K(z,w)\,h(z)^p\,dA_0(z)\le pq\,h(w)^p.
$$

By Hölder's inequality for $K^{1/q}h\cdot K^{1/p}|f|h^{-1}$,

$$
|Pf(z)|^p\le(pq)^{p/q}\,h(z)^p\int_{\mathbb D}K(z,w)\,|f(w)|^p\,h(w)^{-p}\,dA_0(w).
$$

Integrate over $z$ and exchange the integrals by Tonelli's theorem: $\|Pf\|_p^p\le(pq)^{p/q+1}\|f\|_p^p=(pq)^p\|f\|_p^p$, and $pq=p^2/(p-1)$.

*Convergence and holomorphy.* The measure $A_0$ is finite, so $f$ is integrable. For fixed $z\in\mathbb D$ the kernel is bounded in $w$, so the integral that defines $Pf(z)$ converges absolutely. The series $(1-z\bar w)^{-2}=\sum_{n\ge0}(n+1)z^n\bar w^n$ converges uniformly in $w\in\mathbb D$, so $Pf(z)=\sum_{n\ge0}(n+1)c_nz^n$ with $c_n=\int_{\mathbb D}f(w)\bar w^n\,dA_0(w)$. As $|c_n|\le\|f\|_1$, this power series converges in $\mathbb D$.

*The projection.* Let $f\in A^p$ have the Taylor series $\sum_{n\ge0}a_nw^n$. For $0 < R < 1$ it converges uniformly on $|w|\le R$, and integration term by term gives $\int_{|w| < R}f(w)\bar w^n\,dA_0(w)=a_nR^{2n+2}/(n+1)$. Dominated convergence for $R\to1$, with the integrable bound $|f|$, gives $c_n=a_n/(n+1)$, and so $Pf=f$.

This is a proof, and it is not part of the statement.

- Source-check: look in the book of Hedenmalm, Korenblum and Zhu for the boundedness of the Bergman projection on $L^p$, compare the statement with it and give the place. The constant $p^2/(p-1)$ is the one that the proof above gives.

## Depends on

- [The open unit disc](disc.md)
- [Weighted Bergman spaces $A^p_\alpha$ of the unit disc](weighted-bergman-space.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Nonnegative polar integration on the complex plane](../../../real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/nonnegative-polar-integration-on-the-complex-plane.md)
- [The radial factor in the plane integral](../../../real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/the-radial-factor-in-the-plane-integral.md)
- [Taylor series of a holomorphic function on an open disc](../../cauchy-theory/cauchy-integral-theorem-and-formula/taylor-series-on-open-disc.md)
- [The sum of a power series is analytic on its ball of convergence](../../../sequences-and-series/power-series/sum-analytic-on-ball-of-convergence.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- H. Hedenmalm, B. Korenblum and K. Zhu, *Theory of Bergman Spaces*, Graduate Texts in Mathematics 199, Springer, 2000 (not read; unverified).
