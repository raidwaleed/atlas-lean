# Uniform error from a J1 time change at a continuous path

Let $(E,r)$ be a metric space and $T>0$. Let $D([0,T],E)$ consist of paths
that are right-continuous on $[0,T)$ and have left limits in $E$ on $(0,T]$.
For $x,y$ in this space and $\Lambda_T$ the increasing homeomorphisms of
$[0,T]$ onto itself, put

$$
d(x,y)=\inf_{\lambda\in\Lambda_T}\max\left\{
\sup_{0\le t\le T}|\lambda(t)-t|,\;
\sup_{0\le t\le T} r(x(t),y(\lambda(t)))\right\}.
$$

Suppose $x$ is continuous. For $\delta>0$ define its modulus by

$$
w_x(\delta)=\sup\{r(x(s),x(t)):s,t\in[0,T],\ |s-t|\le\delta\}.
$$

For every $y\in D([0,T],E)$ and every real $\delta>d(x,y)$,

$$
\sup_{0\le t\le T}r(x(t),y(t))\le w_x(\delta)+\delta.
$$

No continuity of $y$ or attainment of the infimum is assumed.

## Depends on

- [The J1 distance for metric-valued paths](j1-distance-for-metric-valued-paths.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): the time interval is compact.
- [Càdlàg functions are bounded on compact sets](cadlag-compact-image-is-bounded.md): each path has bounded image.
- [Triangle inequality for pseudometric distance](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md): at $t=\lambda(s)$ compare $x(t)$ with $y(t)$ through $x(s)$.
- [J1 time changes have finite cost](finite-cost-of-j1-time-changes.md): the infimum of the finite costs is below $\delta$, so some time change has both errors below $\delta$.

## Expansion

Use the inverse homeomorphism to control every time, including both endpoints.
Check the orientation of the time change in the real-valued comparison.

## Sources

Derived from the time-change definition. For comparison on real paths on
$[0,1]$: P. Billingsley, *Convergence of Probability Measures*, 2nd ed.,
Wiley (1999), Section 12 (not read; unverified).
