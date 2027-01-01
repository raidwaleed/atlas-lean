# Scalar line integrals under a change of parameter

Let $E$ be a real normed space, let $w:E\to\mathbb R$ and $\gamma:\mathbb R\to E$ be any functions, and let $a\le b$ and $c\le d$ be real numbers. Let $h:\mathbb R\to\mathbb R$ map the open interval $(c,d)$ bijectively onto the open interval $(a,b)$. Suppose that there is a countable set $N\subseteq\mathbb R$ such that, for every $t\in(c,d)$ outside $N$, the function $h$ is differentiable at $t$ and $\gamma$ is differentiable at $h(t)$. Then the [scalar line integrals](scalar-line-integral.md) of $w$ along $\gamma\circ h$ and along $\gamma$ are equal:

$$
\int_c^d w\big(\gamma(h(t))\big)\,\|(\gamma\circ h)'(t)\|\,dt=\int_a^b w(\gamma(u))\,\|\gamma'(u)\|\,du.
$$

A derivative that does not exist counts as $0$, and an integral is given the value $0$ when its integrand is not integrable.

## Remarks

- There is no sign for the orientation. For $h(t)=a+b-t$ and $(c,d)=(a,b)$ the curve is traversed in the opposite direction, and the integral does not change if $\gamma$ is differentiable at all but countably many points of $(a,b)$.
- For $w=1$ the equality says that the two curves have the same integral of the speed.

These remarks are not part of the formal statement.

## Sources

- Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §9.2, Proposition 9.2.15, pp. 78–79, for a continuous weight, piecewise regular curves in Euclidean space and piecewise smooth changes of parameter.

## Related topics

- [Arc length under increasing reparametrization](../../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/arc-length-under-increasing-reparametrization.md)
