# Shortest path between the marked points of two sampled semicircles

Let $N$, $K$, $h$, the points $a_i$, $b_i$ and the triangulation $T$ be as in
[A Delaunay triangulation of two sampled semicircles](two-sampled-semicircles-delaunay-triangulation.md), and assume moreover

$$(N - 2K)\sin\frac{\pi}{2N} \le 1.$$

Mark the points $p = a_K$ and $q = b_K$. Give every segment of $T$ its Euclidean length, and let $d_T(p,q)$ be the minimum total length of
an edge path from $p$ to $q$ in $T$, as in [Stretch factor of a Delaunay triangulation](stretch-factor.md).

**Theorem.**

$$d_T(p,q) = 2N\sin\frac{\pi}{2N} + h .$$

Consequently the stretch factor of $T$ is at least

$$\frac{2N\sin(\pi/(2N)) + h}{\sqrt{4\cos^2(K\pi/N) + \bigl(h + 2\sin(K\pi/N)\bigr)^2}},$$

where the denominator is the distance $\|p - q\|$.

The value $2N\sin(\pi/(2N)) + h$ is the length of two types of paths: along the upper samples from $p$ to $a_N$, down the side $a_N b_0$ and
along the lower samples from $b_0$ to $q$; or along the upper samples from $p$ to $a_0$, down the side $a_0 b_N$ and along the lower samples
from $b_N$ to $q$. The path from $p$ along the upper samples to $a_0$, across the diameter $a_0 a_N$, down the side $a_N b_0$ and along the
lower samples to $q$ has length $4K\sin(\pi/(2N)) + 2 + h$; the assumption above says exactly that it is not shorter.

## Depends on

- [A Delaunay triangulation of two sampled semicircles](two-sampled-semicircles-delaunay-triangulation.md)
- [Stretch factor of a Delaunay triangulation](stretch-factor.md)

## Proof depends on

None.

## Expansion

A good expansion separates the lower bound on $d_T(p,q)$, which compares every segment of $T$ with the change of a distance function
along it, from the matching path.

## Sources

The theorem is derived here, for the construction of
[A Delaunay triangulation of two sampled semicircles](two-sampled-semicircles-delaunay-triangulation.md).
