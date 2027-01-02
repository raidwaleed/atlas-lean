# J1 convergence to a continuous path is uniform convergence

Let $(E,r)$ be a metric space and $T>0$. Let $D([0,T],E)$ be the set of paths $x:[0,T]\to E$ that are right-continuous on $[0,T)$ and have left limits in $E$ on $(0,T]$, let $\Lambda_T$ be the set of increasing homeomorphisms of $[0,T]$, and put

$$
d(x,y)=\inf_{\lambda\in\Lambda_T}\max\Bigl(\sup_{t\in[0,T]}|\lambda(t)-t|,\ \sup_{t\in[0,T]}r\bigl(x(t),y(\lambda(t))\bigr)\Bigr),\qquad x,y\in D([0,T],E).
$$

Let $x:[0,T]\to E$ be continuous, and let $(x_n)$ be any sequence in $D([0,T],E)$.
Then $d(x_n,x)\to0$ if and only if $x_n\to x$ uniformly on $[0,T]$.
In particular $d$ and the uniform metric induce the same topology on the set
$C([0,T],E)$ of continuous paths.

## Depends on

- [The J1 distance for metric-valued paths](j1-distance-for-metric-valued-paths.md)

## Proof depends on

- [The J1 metric on càdlàg paths in a metric space](j1-metric-on-cadlag-paths.md)
- [Càdlàg functions are bounded on compact sets](cadlag-compact-image-is-bounded.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): apply uniform continuity on the compact interval $[0,T]$.
- [Identity time change for metric-space-valued paths](identity-time-change-for-metric-space-valued-paths.md): uniform convergence implies J1 convergence.
- [Uniform error from a J1 time change at a continuous path](uniform-error-from-a-j1-time-change-at-a-continuous-path.md): for the converse use symmetry of $d$ and a fixed small $\delta$.

## Expansion

Check the comparison for real paths on $[0,1]$ in Section 12 and locate the
page. Deduce the metric-space equivalence using uniform continuity of the
limit path, without assuming the approximating paths are continuous.

## Related results

- [The J1 distance is bounded by the uniform distance](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist-le-i-sup-edist.md), for real-valued functions.
- [Continuous paths embed continuously in the Skorokhod space](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/continuous-of-continuous.md), for the real-valued inclusion.

## Sources

Derived from the time-change definition. For comparison on real paths on
$[0,1]$: P. Billingsley, *Convergence of Probability Measures*, 2nd ed.,
Wiley (1999), Section 12 (not read; unverified).
