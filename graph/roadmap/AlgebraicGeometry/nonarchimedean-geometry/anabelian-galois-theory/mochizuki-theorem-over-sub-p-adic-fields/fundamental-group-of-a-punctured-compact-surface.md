# Fundamental group of a compact orientable surface with finitely many points removed

Let $S$ be a compact connected orientable surface without boundary, of genus $g$: homeomorphic to the sphere if $g=0$, and otherwise to the quotient of the closed unit disc by the [orientable gluing relation](../../../../Topology/manifolds-geometric-topology/classification-of-surfaces/orientable-rel.md) with $p=g$ and $n=0$, as on the page on the [classification of compact surfaces](../../../../Topology/manifolds-geometric-topology/classification-of-surfaces/classification-of-surfaces.md). let $p_1,\dots,p_r$ be distinct points of $S$, with $r\ge0$, let $S^\circ=S\setminus\{p_1,\dots,p_r\}$, and let

$$\Gamma_{g,r}=\langle a_1,b_1,\dots,a_g,b_g,c_1,\dots,c_r\mid[a_1,b_1]\cdots[a_g,b_g]\,c_1\cdots c_r=1\rangle .$$

1. There is an isomorphism from $\Gamma_{g,r}$ onto the topological fundamental group of $S^\circ$ that sends each $c_j$ to the class of a loop based at the base point that runs along a path to a small circle about $p_j$, once around that circle and back along the path. Another choice of the path changes this class by conjugation.
2. If $S^\circ=Y(\mathbb C)$ for a curve $Y=\overline{Y}\setminus\{y_1,\dots,y_r\}$ as on the page on [Riemann's existence theorem](riemann-existence-for-finite-etale-coverings-of-a-complex-curve.md), with $p_j=y_j$, then under the isomorphism of that page the image of $c_j$ in the profinite completion topologically generates an inertia subgroup of $\pi_1^{\mathrm{\acute{e}t}}(Y)$ at $y_j$; these inertia subgroups are determined up to conjugacy.

## Depends on

- [Classification of compact surfaces](../../../../Topology/manifolds-geometric-topology/classification-of-surfaces/classification-of-surfaces.md), for the genus of $S$
- [Riemann's existence theorem for finite étale coverings of a complex curve](riemann-existence-for-finite-etale-coverings-of-a-complex-curve.md), for item 2

## Expansion

- Source check: compare with the cited source.

## Sources

- Alexander Grothendieck and Michèle Raynaud, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in Mathematics 224, Springer, 1971 ([doi:10.1007/BFb0058656](https://doi.org/10.1007/BFb0058656)), Exposé XIII, Corollary 2.12 (not read; unverified).
