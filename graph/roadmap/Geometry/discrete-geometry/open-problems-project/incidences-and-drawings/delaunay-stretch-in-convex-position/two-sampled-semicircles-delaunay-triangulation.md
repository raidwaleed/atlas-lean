# A Delaunay triangulation of two sampled semicircles

Let $N \ge 3$ and $K$ be integers with $1 \le K < N/2$, and let $h > 0$ be real. For $0 \le i \le N$ put

$$a_i = \left(\cos\frac{i\pi}{N},\ \sin\frac{i\pi}{N}\right), \qquad b_i = \left(-\cos\frac{i\pi}{N},\ -h - \sin\frac{i\pi}{N}\right).$$

The points $a_0, \dots, a_N$ sample the upper half of the unit circle centred at $(0,0)$ at equal angles, from $a_0 = (1,0)$ to
$a_N = (-1,0)$. The point $b_i$ is the image of $a_i$ under the point reflection $\sigma(x,y) = (-x, -h-y)$ through $(0,-h/2)$, so
$b_0, \dots, b_N$ sample the lower half of the unit circle centred at $(0,-h)$, from $b_0 = (-1,-h)$ to $b_N = (1,-h)$. Let $P$ be the
set of these $2N+2$ points.

Let $T$ be the following set of closed segments:

- the sides $a_i a_{i+1}$ and $b_i b_{i+1}$ for $0 \le i < N$;
- in the polygon $a_0 a_1 \cdots a_N$: the segments $a_{K-j} a_{K+j}$ for $1 \le j \le K$, the segments $a_{K-j} a_{K+j+1}$ for
  $1 \le j \le K-1$, and the segments $a_0 a_t$ for $2K < t \le N$; they zigzag outward from $a_K$ until they reach $a_0$, then fan out
  from $a_0$, and the last one is the diameter $a_0 a_N$;
- the images of the segments of the previous item under $\sigma$, that is, the same segments with $b$ in place of $a$;
- the sides $a_0 b_N$ and $a_N b_0$ of the rectangle with corners $a_0, a_N, b_0, b_N$, each of length $h$, and its diagonal $a_N b_N$.

**Theorem.** Every point of $P$ is a vertex of the convex hull of $P$, and $T$ is a
[Delaunay triangulation](../../../../../ComputerScience/computational-geometry/delaunay-triangulations/delaunay-triangulation.md) of $P$
with the convention of [Stretch factor of a Delaunay triangulation](stretch-factor.md): $T$ is a triangulation of $P$, and the open
circumdisk of each of its triangles contains no point of $P$.

The circumcircle of every triangle in the polygon $a_0 \cdots a_N$ is the unit circle centred at $(0,0)$, that of every triangle in the
polygon $b_0 \cdots b_N$ is the unit circle centred at $(0,-h)$, and that of the two triangles of the rectangle is the circle through its four
corners. Each of these circles passes through more than three points of $P$, so the triangulation of each of the three polygons is a choice.

## Depends on

- [Sets containing a convex $n$-gon](../../../part-01/convex-and-general-position-of-point-sets/has-convex-ngon.md), taking the whole set as the vertices.
- [Delaunay triangulation](../../../../../ComputerScience/computational-geometry/delaunay-triangulations/delaunay-triangulation.md)
- [Stretch factor of a Delaunay triangulation](stretch-factor.md), for the convention for cocircular sites.

## Proof depends on

None.

## Expansion

A good expansion separates convex position from the three empty-circle checks, and compares the construction with the one of Bose et
al. (§2, Figure 3).

## Sources

The construction and the theorem are derived here. The convention for cocircular sites is that of P. Bose, L. Devroye, M. Löffler,
J. Snoeyink and V. Verma, *Almost all Delaunay triangulations have stretch factor greater than $\pi/2$*, Computational Geometry 44
(2011), 121–127, §1, p. 121 (not read; unverified).
