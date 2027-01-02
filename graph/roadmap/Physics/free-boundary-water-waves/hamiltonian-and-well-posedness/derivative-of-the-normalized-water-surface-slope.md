# Derivative of the normalized water surface slope and its ellipticity bounds

Let $d\ge 1$ be an integer. Use the Euclidean norm $|\cdot|$ and inner product $\cdot$ on $\mathbb R^d$. For a slope $p\in\mathbb R^d$, define, with the [real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md),

$$
w(p)=\sqrt{1+|p|^2},\qquad F(p)=\frac{p}{w(p)}.
$$

1. At every $p$, including $p=0$, the map $F$ is [Fréchet differentiable](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md), and its derivative is the linear map

    $$
    DF(p)h=\frac{h}{w(p)}-\frac{p\,(p\cdot h)}{w(p)^3},\qquad h\in\mathbb R^d.
    $$

2. It is symmetric: $k\cdot DF(p)h=h\cdot DF(p)k$ for all $h,k\in\mathbb R^d$.

3. For every $p,\xi\in\mathbb R^d$,

    $$
    \frac{|\xi|^2}{w(p)^3}
    \le \xi\cdot DF(p)\xi
    =\frac{(1+|p|^2)|\xi|^2-(p\cdot\xi)^2}{w(p)^3}
    \le \frac{|\xi|^2}{w(p)}.
    $$

4. For every real $M\ge 0$, the following bounds hold uniformly for all slopes $|p|\le M$ and all $\xi\in\mathbb R^d$:

    $$
    (1+M^2)^{-3/2}|\xi|^2\le \xi\cdot DF(p)\xi\le |\xi|^2.
    $$

See [Slope factor of a water surface](slope-factor-of-a-water-surface.md) for $w$, [Normalized slope of a water surface](normalized-slope-of-a-water-surface.md) for $F$, and [Mean curvature of a water-wave surface as the divergence of the normalized slope](mean-curvature-as-divergence-of-the-normalized-slope.md) for the use of $F$ in the mean curvature.

## Proof sketch

The proof uses:

- [Linear approximation of a bounded bilinear map](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-bounded-bilinear-map/linear-approximation-of-a-bounded-bilinear-map.md): scalar multiplication of a vector.

## Sources

- The derivative, its symmetry, the quadratic form and the ellipticity bounds are derived here. For the flux convention only, see [Mean curvature of a water-wave surface](mean-curvature-of-a-water-wave-surface.md) and its reference (not read; unverified).
