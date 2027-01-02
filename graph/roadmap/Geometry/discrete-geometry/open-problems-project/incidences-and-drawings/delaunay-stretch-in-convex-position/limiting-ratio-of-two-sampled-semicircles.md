# Limiting ratio of the construction with two sampled semicircles

Fix $h > 0$. For each integer $N \ge 3$ let $K_N$ be the least integer $K$ with $(N - 2K)\sin(\pi/(2N)) \le 1$; then $1 \le K_N < N/2$. Let
$T_N$ be the triangulation of
[A Delaunay triangulation of two sampled semicircles](two-sampled-semicircles-delaunay-triangulation.md) for $N$, $K = K_N$ and $h$, let
$p_N = a_{K_N}$ and $q_N = b_{K_N}$, and let $d_{T_N}$ be the edge-path distance in $T_N$ with Euclidean edge lengths, as in
[Stretch factor of a Delaunay triangulation](stretch-factor.md).

**Theorem.** As $N \to \infty$,

$$\frac{d_{T_N}(p_N, q_N)}{\|p_N - q_N\|} \;\longrightarrow\; R(h) = \frac{\pi + h}{\sqrt{4\sin^2 1 + (h + 2\cos 1)^2}} .$$

Over $h > 0$, the function $R$ is largest at $h^* = 4\sin^2 1/(\pi - 2\cos 1) - 2\cos 1 = 0.29363\ldots$, where

$$R(h^*) = \sqrt{1 + \left(\frac{\pi - 2\cos 1}{2\sin 1}\right)^2} = 1.58105\ldots .$$

In the limit the marked points sit at angle $\pi/2 - 1$ from $(1,0)$ and from $(-1,-h)$ on their semicircles. The theorem concerns this one
pair of points; the stretch factor of $T_N$ is at least the ratio for that pair.

## Depends on

- [A Delaunay triangulation of two sampled semicircles](two-sampled-semicircles-delaunay-triangulation.md)
- [Stretch factor of a Delaunay triangulation](stretch-factor.md)

## Proof depends on

- [Shortest path between the marked points of two sampled semicircles](marked-points-of-two-sampled-semicircles.md), for the exact value of
  $d_{T_N}(p_N, q_N)$.

## Expansion

A good expansion separates the limit of the ratio from the maximisation over $h$.

## Sources

The theorem is derived here, for the construction of
[A Delaunay triangulation of two sampled semicircles](two-sampled-semicircles-delaunay-triangulation.md).
