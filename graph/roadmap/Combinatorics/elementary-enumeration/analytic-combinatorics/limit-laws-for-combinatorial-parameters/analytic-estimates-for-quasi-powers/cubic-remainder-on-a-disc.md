# Cubic remainder for a holomorphic function on a disc

Let $c\in\mathbb C$, $r>0$ and $M\ge 0$. Suppose that $f$ is holomorphic on the open
disc $D=\{u\in\mathbb C:|u-c|<r\}$ and that $|f^{(3)}(u)|\le M$ for every $u\in D$.
For every $w\in\mathbb C$ with $|w|<r$,

$$
\left|f(c+w)-f(c)-f'(c)w-\frac{f''(c)}{2}w^2\right|
\le \frac{M}{6}|w|^3.
$$

This includes $w=0$ and $M=0$. There is no assumption on the boundary of the disc.

See [Holomorphic function](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md) and [Complex derivative at a point](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/complex-derivative.md) for the notions used.

## Proof sketch

[Holomorphy on the open disc gives complex derivatives of all orders](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/holomorphic-is-infinitely-differentiable.md) along the segment, including its end points. Separate the derivatives along the complex segment from $c$ to $c+w$ from the choice of a real projection that preserves the magnitude of the remainder. The chain rule with a real parameter gives the derivatives along the segment; Taylor's theorem with the Lagrange remainder is applied to the real-valued projection on $[0,1]$.

## Sources

The bound is derived here.
