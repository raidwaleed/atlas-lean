# Averaging a single coordinate segment in a cube

Let $Q=\prod_{i=1}^n[a_i,a_i+\ell]$ with $n\ge1$ and $\ell>0$. Let $u$ be real and continuously differentiable on an open neighbourhood of $Q$, and let $1\le p<\infty$. For $x,y\in Q$ set

$$
z_j(x,y)=(y_1,\ldots,y_j,x_{j+1},\ldots,x_n)\qquad(0\le j\le n).
$$

Thus $z_0=x$ and $z_n=y$. Write $\langle\cdot\rangle_Q$ and $\langle\cdot\rangle_{Q\times Q}$ for averages with respect to Lebesgue measure on the indicated sets. For $1\le j\le n$ put $w_j(s)=2(s-a_j)(a_j+\ell-s)/\ell^2$. Then

$$
\left\langle |u(z_j)-u(z_{j-1})|^p\right\rangle_{Q\times Q}
\le \ell^p\left\langle w_j(x_j)|\partial_j u(x)|^p\right\rangle_Q
\le \frac{\ell^p}{2}\left\langle |\partial_j u|^p\right\rangle_Q.
$$

The two endpoints of the segment differ only in coordinate $j$, and the whole segment stays in $Q$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Coordinate cube](../../../../Geometry/discrete-geometry/packings-and-coverings/coverings-of-bodies-and-spaces/hadwiger-covering-and-illumination-problem/cube-coverings/coordinate-cube.md)
- [Spatial mean](../../sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- The partial derivative in direction $j$ is the derivative of the restriction to the corresponding coordinate line.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- A continuously differentiable function on a compact interval is absolutely continuous. Continuous functions on the closed cube are bounded and integrable there.
- Normalized Lebesgue measure on a product of intervals of positive length is the product of the normalized measures on its factors.

## Expansion

Check the cube convention in the source. Average over the two endpoints in the changing coordinate first. For fixed $s$ count both orders of the endpoints that straddle $s$. Treat $p=1$ by the integral triangle inequality.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, for the same-cube estimate. The weighted segment bound is derived here.
