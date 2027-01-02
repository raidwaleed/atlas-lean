# Smooth primitive of a (0,1)-form on complex n-space

Let $n\ge0$ be an integer and let $g_1,\ldots,g_n:\mathbb C^n\to\mathbb C$ be any functions, the coefficients of the $(0,1)$-form $g=\sum_{j=1}^n g_j\,d\bar z_j$. A function $u:\mathbb C^n\to\mathbb C$ is called a smooth primitive of $g$ when $u$ is infinitely differentiable as a function of the $2n$ real coordinates of $\mathbb C^n$ and, at every point of $\mathbb C^n$,

$$
\frac{\partial u}{\partial\bar z_j}=g_j\qquad(1\le j\le n).
$$

Here $\partial/\partial\bar z_j=\tfrac12(\partial/\partial x_j+i\,\partial/\partial y_j)$ for $z_j=x_j+iy_j$. For $n=0$ there is no equation, and smoothness is the only condition.

See [Compatible compactly supported data for the scalar ∂̄ equation](compatible-compactly-supported-data.md) for smooth coefficients with compact support that satisfy the compatibility condition.

## Remarks

- A smooth primitive need not have compact support, even when $g$ does: for $n\ge1$ every nonzero constant function is a smooth primitive of $g=0$, and it vanishes nowhere.
- If $g$ has a smooth primitive, then each $g_j$ is infinitely differentiable, and $\partial g_k/\partial\bar z_\ell=\partial g_\ell/\partial\bar z_k$ for all $k$ and $\ell$, because the second partial derivatives of $u$ commute.

These remarks are not part of the definition.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §4.2, scalar inhomogeneous problem, p. 132.
