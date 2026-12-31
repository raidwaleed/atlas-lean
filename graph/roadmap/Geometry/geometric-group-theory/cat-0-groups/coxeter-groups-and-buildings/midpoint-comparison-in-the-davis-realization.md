# Midpoint comparison in the Davis realization

Let $\Delta$ be a building of type $(W,S)$ with $S$ finite, of arbitrary thickness and not necessarily locally finite. Write $\mathcal C$ for its chambers and $\delta$ for its Weyl distance. Let $K$ be the fundamental chamber of the Davis complex $\Sigma(W,S)$ with mirrors $K_s$. Put $S(u)=\{s\in S:u\in K_s\}$ and $W_T=\langle T\rangle$ for $T\subseteq S$.

In the Davis realization $X=|\Delta|_D$, two points $(a,u),(b,v)\in\mathcal C\times K$ represent the same point exactly when $u=v$ and $\delta(a,b)\in W_{S(u)}$. Equip $X$ with the piecewise Euclidean length metric $d$ induced by the Moussong metric on the chamber copies.

The claim is that $(X,d)$ is a complete $\mathrm{CAT}(0)$ space. Each pair $x,y\in X$ is joined by a unique constant-speed geodesic $\gamma:[0,1]\to X$ from $x$ to $y$. Its midpoint $m=\gamma(1/2)$ satisfies, for every $z\in X$,

$$
d(z,m)^2\le \frac{d(z,x)^2+d(z,y)^2}{2}-\frac{d(x,y)^2}{4}.
$$

More generally, for $0\le t\le 1$ let $p_t$ be the point of the segment at distance $t\,d(x,y)$ from $x$. Then

$$
d(z,p_t)^2\le (1-t)d(z,x)^2+t\,d(z,y)^2-t(1-t)d(x,y)^2.
$$

## Depends on

- [Tits buildings and apartments](tits-building-and-apartments.md)
- [Davis complex of a Coxeter system](davis-complex-of-a-coxeter-system.md), with the Moussong metric
- [Geodesic segment](../../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md), [CAT(0) space](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md) and [complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)

## Proof depends on

- [Apartment retraction and finite-shape completeness](apartment-retraction-and-finite-shape-completeness.md), including the type-preserving chamber retraction centered at a chamber of the target apartment containing the midpoint
- [Moussong's theorem](davis-complex-is-cat0.md) for each apartment
- [Midpoint inequality in a CAT(0) space](../cat-0-geometry-and-flat-torus/cat-0-comparison-and-metric-convexity.md) in the apartment
- [Continuous midpoint-convex functions are convex](../../../../Analysis/real-functions/continuity-and-functional-equations/convex-on-ioo-of-continuous-on-of-midpoi.md) for comparison at all parameters

## Sources

- Michael W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society Monographs 32, Princeton University Press, 2008, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691131382/the-geometry-and-topology-of-coxeter-groups), [DOI 10.1515/9781400845941](https://doi.org/10.1515/9781400845941), Sections 18.2 and 18.3, Theorem 18.3.1 and Lemmas 18.3.3–18.3.5, and Appendix I, Lemma I.2.15 (not read; unverified).
