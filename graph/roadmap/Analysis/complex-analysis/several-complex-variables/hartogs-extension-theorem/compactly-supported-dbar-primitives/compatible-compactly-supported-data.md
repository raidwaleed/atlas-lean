# Compatible compactly supported data for the scalar ∂̄ equation

Let $n\ge0$ be an integer and let $g_1,\ldots,g_n:\mathbb C^n\to\mathbb C$ be functions, the coefficients of the $(0,1)$-form $g=\sum_{j=1}^n g_j\,d\bar z_j$. The form $g$ is called compatible compactly supported data for the scalar $\bar\partial$ equation when the following three conditions hold:

- each $g_j$ is infinitely differentiable as a function of the $2n$ real coordinates of $\mathbb C^n$;
- for each $j$ the closure of $\{z\in\mathbb C^n:g_j(z)\ne0\}$ is compact;
- at every point of $\mathbb C^n$,

    $$
    \frac{\partial g_k}{\partial\bar z_\ell}=\frac{\partial g_\ell}{\partial\bar z_k}\qquad(1\le k,\ell\le n).
    $$

Here $\partial/\partial\bar z_j=\tfrac12(\partial/\partial x_j+i\,\partial/\partial y_j)$ for $z_j=x_j+iy_j$. For $n=0$ there are no coefficients, and the three conditions hold trivially.

See [Support of a (0,1)-form on complex n-space](support-of-a-zero-one-form.md) for the support of $g$, and [Smooth primitive of a (0,1)-form on complex n-space](smooth-primitive-of-a-zero-one-form.md) for the smooth solutions of the $\bar\partial$ equation.

## Remarks

For $n=1$ the third condition holds trivially, because $k=\ell=1$. This is not part of the definition.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §4.2, equation (4.1) in Theorem 4.2.1, p. 132.
