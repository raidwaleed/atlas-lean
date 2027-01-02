# Upper density of a measurable planar set

Let $A\subseteq\mathbb R^2$ be a set, for instance a Lebesgue measurable one, and let $x$ be a point of the plane. Let $B(x,R)$ be the open Euclidean disk of radius $R$ about $x$, and let $\lambda$ denote Lebesgue outer measure, which is the area on measurable sets. The upper density of $A$ about $x$ is

$$
\overline\delta(A)=\limsup_{R\to\infty}
\frac{\lambda(A\cap B(x,R))}{\lambda(B(x,R))},
$$

with the ratio taken in $[0,\infty]$. The centre $x$ is held fixed as the radius grows.

Source: G. Ambrus, A. Csiszárik, M. Matolcsi, D. Varga and P. Zsámboki, [*The density of planar sets avoiding unit distances*, §1, p. 2, definition preceding (1)](https://arxiv.org/pdf/2207.14179v3#page=2), specialized to the plane; published in *Math. Program.* 207 (2024), 303–327, [doi:10.1007/s10107-023-02012-9](https://doi.org/10.1007/s10107-023-02012-9).

## Remarks

These remarks are not part of the formal statement.

The value is the same for every choice of centre (`MathlibExt.Geometry.PlanarUpperDensity.upperDensity_eq`).
