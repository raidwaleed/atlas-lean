# One-period projective angle selects the separated index

Let $\ell > 0$ and let $p\in C^1(\mathbb R)$ and $q,r\in C(\mathbb R)$ be real and
$\ell$-periodic, with $p,r > 0$. For real $E,\alpha$ solve

$$
-(pu')'+qu=Eru,\qquad (u(0),p(0)u'(0))=(\sin\alpha,\cos\alpha).
$$

Write $(u,pu')=\rho(\sin\theta,\cos\theta)$ with $\rho > 0$ and choose the
[continuous Prüfer angle](../../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/prufer-radius-and-continuous-phase.md)
by $\theta(0)=\alpha$. Put $P_E(\alpha)=\theta(\ell)$ and $D(E,\alpha)=P_E(\alpha)-\alpha$.

The displacement $D$ is jointly continuous and $\pi$-periodic in $\alpha$. At each fixed $E$,

$$
\max_{0\le\alpha\le\pi}D(E,\alpha)-\min_{0\le\alpha\le\pi}D(E,\alpha) < \pi .
$$

Thus every line that returns to itself at this energy has the same integer return index
$j=D(E,\alpha)/\pi$. A return means that the endpoint states span the same line, not that
they coincide. The multiplier may be negative.

For the [common separated boundary angle](endpoint-conditions-over-one-coefficient-period.md)
$0\le\alpha < \pi$, the roots in $E$ of

$$
P_E(\alpha)=\alpha+j\pi
$$

are the separated eigenvalues $\lambda_j(\alpha)$ in increasing order. There is exactly one
root for each integer $j\ge 0$ when $0 < \alpha < \pi$, and for each $j\ge 1$ when $\alpha=0$
(Dirichlet), with no other indices. Each branch $\lambda_j$ is continuous on its angle domain.

## Depends on

- [Coupled and equal-angle separated conditions over one period](endpoint-conditions-over-one-coefficient-period.md)
- [Prüfer coordinates of a nonzero solution](../../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/prufer-radius-and-continuous-phase.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Fundamental matrix of a linear system](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md)
- [Joint continuity of the solution operator](../../../../ordinary-differential-equations/dependence-on-initial-data/continuous-on-linear-solution-operator.md)
- [Differential equations for the Prüfer phase and radius](../../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/prufer-system-for-a-regular-equation.md)
- [Real and simple eigenvalues for separated conditions](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/symmetry-and-simple-eigenvalues.md)
- [Terminal phase at the ordered shooting eigenvalues](../../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/terminal-phase-at-ordered-eigenvalues.md), with right angle $\pi$ in the Dirichlet case
- [The left shooting phase increases with the parameter](../../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/order-of-the-shooting-phase-in-the-parameter.md)

## Expansion

Separate continuity as the initial line varies from the oscillation bound on one period of
angles. Keep the spatial lift even when one component of the state vanishes.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*][teschlODEpreliminary], author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.6, (5.131)–(5.134), pp. 180–181 (not read; unverified), for the boundary-angle setting.
- The common-angle return index and continuity statement are derived here.

[teschlODEpreliminary]: https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf
