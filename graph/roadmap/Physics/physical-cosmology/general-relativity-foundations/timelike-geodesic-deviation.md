# Geodesic deviation as tidal acceleration

Let $(M,g)$ be a smooth spacetime without boundary of signature $(-,+,+,+)$ with Levi-Civita connection $\nabla$. Let $I$ be a nonempty open real interval and $\varepsilon>0$. Suppose $F:(-\varepsilon,\varepsilon)\times I\to M$ is smooth and every curve $t\mapsto F(s,t)$ is a unit-speed timelike geodesic: $g(\partial_t F,\partial_t F)=-1$ and $D_t\partial_t F=0$ throughout the rectangle. Here $D_t$ denotes covariant differentiation along the curves.

Along $\gamma(t)=F(0,t)$ write $U(t)=\partial_t F(0,t)$ for the velocity and $J(t)=\partial_s F(0,t)$ for the separation field. With $R(X,Y)Z=\nabla_X\nabla_Y Z-\nabla_Y\nabla_X Z-\nabla_{[X,Y]}Z$, the tidal acceleration is given by the Jacobi equation

$$
D_t^2J=R(U,J)U=-R(J,U)U\qquad(t\in I).
$$

No orthogonality of $J$ to $U$ is assumed. At any time when $J$ is a scalar multiple of $U$, the relative acceleration is zero.

## Depends on

- [Spacetime](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/spacetime.md): the smooth torsion-free metric connection.
- [Proper time and freely falling test particles](geodesic-motion-proper-time.md): the unit-speed convention for free fall.
- [Timelike vectors](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/is-timelike.md)
- [Geodesic velocity curves](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/is-geodesic-velocity-curve-on.md)
- [Torsion and the interchange of variation derivatives](variation-derivative-symmetry.md): covariant differentiation along $F$.
- [Curvature of a covariant derivative on extensions](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/extend-curvature.md)

## Proof depends on

- [Nondegeneracy of a Lorentzian metric](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/nondegenerate.md): uniqueness of a vector with prescribed metric pairings.
- [Torsion and the interchange of variation derivatives](variation-derivative-symmetry.md)
- [Curvature and the commutator along a variation](curvature-commutator-along-a-variation.md)
- [Antisymmetry of the curvature expression](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/extend-curvature-antisymm.md)

## Expansion

- Equivalence of the metric-pairing definition of a geodesic and $D_t U=0$ for the pullback derivative along each parameter line.

## Sources

- David Tong, *General Relativity*, [chapter 3](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S3.html), University of Cambridge lecture notes, §3.3.4, Eq. (3.128) ($\nabla_X\nabla_X S = R(X, S)X$), with the curvature convention (3.106) of §3.2.2 (not read; unverified).
- Leonard Susskind and André Cabannes, [*General Relativity: The Theoretical Minimum*](https://www.hachettebookgroup.com/titles/leonard-susskind/general-relativity/9781541601789/), Basic Books, 2023.

The Jacobi equation is derived here. Part 3 of the head commit message gives the proof. We credit Tong for the equation and the curvature convention.
