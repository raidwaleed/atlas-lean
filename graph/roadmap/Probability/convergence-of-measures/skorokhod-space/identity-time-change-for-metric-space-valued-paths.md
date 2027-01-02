# Identity time change for metric-space-valued paths

Let $(E,r)$ be a metric space and $T>0$. Let $D([0,T],E)$ consist of paths
that are right-continuous on $[0,T)$ and have left limits in $E$ on $(0,T]$.
For $x,y$ in this space and $\Lambda_T$ the increasing homeomorphisms of
$[0,T]$ onto itself, put

$$
d(x,y)=\inf_{\lambda\in\Lambda_T}\max\left\{
\sup_{0\le t\le T}|\lambda(t)-t|,\;
\sup_{0\le t\le T} r(x(t),y(\lambda(t)))\right\}.
$$

For all $x,y\in D([0,T],E)$,

$$
d(x,y)\le\sup_{0\le t\le T} r(x(t),y(t)).
$$

Neither path needs to be continuous.

## Depends on

- [The J1 distance for metric-valued paths](j1-distance-for-metric-valued-paths.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): the time interval is compact.
- [Càdlàg functions are bounded on compact sets](cadlag-compact-image-is-bounded.md): each path has bounded image.
- [Triangle inequality for pseudometric distance](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md): bound the distances using the two starting points.

## Expansion

Use the identity homeomorphism and compare the real-valued specialization
with the cited setting.

## Related results

- [The J1 distance is bounded by the uniform distance](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist-le-i-sup-edist.md), for real-valued functions.

## Sources

Derived from the time-change definition. For comparison on real paths on
$[0,1]$: P. Billingsley, *Convergence of Probability Measures*, 2nd ed.,
Wiley (1999), Section 12 (not read; unverified).
