# Normal coordinates and tidal acceleration at an event

Let $p$ be an event in a smooth spacetime $(M,g)$ without boundary, of signature $(-,+,+,+)$, and let $\nabla$ be its Levi-Civita connection. Given an orthonormal basis of $T_pM$ with timelike first vector, there are geodesic normal coordinates $x$ centred at $p$ in that basis: the geodesic with initial velocity of components $v$ has coordinates $tv$ for small $t$. In these coordinates the coefficients defined by $\nabla_{\partial_i}\partial_j=\sum_k\Gamma^k_{ij}\partial_k$ satisfy $\Gamma^k_{ij}(p)=0$ for all $i,j,k$.

Let $\gamma(t)=F(0,t)$ pass through $p$ at $t_0$, where $F(s,t)$ is a smooth variation by unit-speed timelike geodesics on an open rectangle about $(0,t_0)$. Put $U=\dot\gamma(t_0)$ and $J(t)=\partial_sF(0,t)$. The coordinate acceleration $(x\circ\gamma)''(t_0)$ vanishes, but the covariant relative acceleration has components

$$
\bigl(D_t^2J(t_0)\bigr)^k
=\bigl(R_p(U,J(t_0))U\bigr)^k
=\sum_{i,j,\ell}U^iJ^j(t_0)U^\ell
\bigl(\partial_i\Gamma^k_{j\ell}-\partial_j\Gamma^k_{i\ell}\bigr)(p),
$$

where $D_t$ is covariant differentiation along $\gamma$ and $R(X,Y)=[\nabla_X,\nabla_Y]-\nabla_{[X,Y]}$. If this vector is nonzero, no change of coordinates makes all its components zero.

## Depends on

- [Spacetime](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/spacetime.md)
- [Geodesic deviation as tidal acceleration](timelike-geodesic-deviation.md): the separation field and its covariant acceleration.
- [Curvature of a connection in coordinates](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/levi-civita-connection/curvature.md)

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md)
- [Smooth dependence on initial data](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md)
- [Inverse function theorem on manifolds](../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/of-is-invertible-mfderiv.md)
- [The bracket criterion for zero torsion](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/covariant-derivatives-and-affine-connections/torsion-of-a-tangent-connection/torsion-free-bracket-criterion.md)

## Expansion

- Existence of the local exponential map at $p$ with $d(\exp_p)_0=\mathrm{id}_{T_pM}$.
- Existence of geodesic normal coordinates centred at $p$.

## Sources

- David Tong, *General Relativity*, [chapter 3](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S3.html), University of Cambridge lecture notes, §3.3.4, Eq. (3.128) ($\nabla_X\nabla_X S = R(X, S)X$), with the curvature convention (3.106) of §3.2.2 (not read; unverified).
- Leonard Susskind and André Cabannes, [*General Relativity: The Theoretical Minimum*](https://www.hachettebookgroup.com/titles/leonard-susskind/general-relativity/9781541601789/), Basic Books, 2023.

The existence of geodesic normal coordinates centred at $p$ with $\Gamma^k_{ij}(p)=0$, the vanishing of the coordinate acceleration at $p$ and the component formula for tidal acceleration are derived here. Part 4 of the head commit message gives the proofs. The sources above are cited only for the deviation equation and the curvature convention.
