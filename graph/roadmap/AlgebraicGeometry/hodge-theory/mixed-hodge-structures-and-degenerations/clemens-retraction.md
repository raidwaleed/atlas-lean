# Clemens’s deformation retraction onto the central fibre

Let $f:\mathcal X\to\Delta$ be a proper flat holomorphic map onto the
complex unit disc, smooth over $\Delta^*=\Delta\setminus\{0\}$. Suppose
$\mathcal X$ is a smooth complex manifold of dimension $n+1$, $n\ge 0$,
and either $f$ is projective or $\mathcal X$ is Kähler. Assume that
$X_0=f^{-1}(0)$ is a reduced simple normal crossings divisor: its components
are smooth and near each point of $X_0$ the map is $f=z_1\cdots z_r$ in
local coordinates, with $1\le r\le n+1$.

According to [C. H. Clemens, *Degeneration of Kähler manifolds* (§§4–5)][clemens1977degeneration] (not read; unverified),
for all sufficiently small $\epsilon>0$ the central fibre is a deformation
retract of the closed tube $M=f^{-1}(\{|t|\le\epsilon\})$. That is, there
is a continuous map $h:[0,1]\times M\to M$ with

$$
h(0,x)=x,\qquad h(1,x)\in X_0\quad(x\in M),\qquad
h(s,x)=x\quad(s\in[0,1],\ x\in X_0).
$$

## Depends on

- [Semistable degeneration](semistable-degeneration-and-steenbrink-complex.md)
- [Homotopy relative to a subspace](../../../Topology/algebraic-topology/homotopy-theory/homotopy-relative-to-a-subspace.md)

## Proof depends on

- [Homotopy equivalence](../../../Topology/algebraic-topology/homotopy-theory/mapping-cylinders/homotopy-equivalence.md)
- [Existence of Riemannian metrics](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spaces-of-riemannian-metrics/riemannian-metric-existence.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [A radial lift with decaying speed near a crossings divisor](a-radial-lift-with-decaying-speed-near-a-crossings-divisor.md)
- [Finite length collapse of a compact tube](finite-length-collapse-of-a-compact-tube.md)

## Expansion

Use the radial lift with $m=n+1$. By properness every sufficiently small closed tube lies in its domain together with the zero set. The finite length estimate gives a homotopy fixing $X_0$ even at the limiting time. In particular the inclusion is a homotopy equivalence, with inverse the endpoint map into $X_0$.

An alternative route would triangulate the pair $(M,X_0)$ with $X_0$ a subcomplex and compare nested tubes over annuli. The direct construction does not require that triangulation. The relevant inputs for the alternative are:

- [Local products for smooth proper submersions](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/submersions/local-products-for-smooth-proper-submersions.md)
- [A CW subcomplex is a cofibration](../../../Topology/algebraic-topology/homotopy-theory/cw-pair-cofibration.md)
- [Deformation retraction for a cofibration that is a homotopy equivalence](../../../Topology/not-yet-classified/relative-homotopy-inverse/exists-deformation-retraction.md)

## Sources

- [C. H. Clemens, *Degeneration of Kähler manifolds* (Duke Math. J. 44, 1977, §§4–5)][clemens1977degeneration] (not read; unverified).

[clemens1977degeneration]: https://doi.org/10.1215/S0012-7094-77-04410-6
