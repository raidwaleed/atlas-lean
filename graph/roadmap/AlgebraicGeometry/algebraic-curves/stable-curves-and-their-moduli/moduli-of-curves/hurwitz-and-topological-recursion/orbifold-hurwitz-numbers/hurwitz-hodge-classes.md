# Hurwitz–Hodge bundles and their Chern classes

Let $r\ge1$ and $g,n\ge0$ be integers with $2g-2+n>0$, and let $\overline{\mathcal M}=\overline{\mathcal M}_{g,n}(B\mathbb Z_r)$ be the [stack of torsors under $\mathbb Z_r$ on stable twisted curves](cyclic-torsors-on-stable-twisted-curves.md) over $\mathbb C$. The total space of the universal torsor is a family $q\colon\mathcal P\to\overline{\mathcal M}$ of nodal curves, possibly disconnected, with a fibrewise action of $\mathbb Z_r$. The sheaf $q_*\omega_q$ is locally free. Let $h\in\mathbb Z_r$ act on it by pullback of differentials along the action of $-h$ on $\mathcal P$.

For $k\in\mathbb Z_r$ the *Hurwitz–Hodge bundle* $\mathbb E^{(k)}\subseteq q_*\omega_q$ is the subsheaf on which every $h\in\mathbb Z_r$ acts as multiplication by $e^{2\pi ikh/r}$. The sheaf $q_*\omega_q$ is the direct sum of the $\mathbb E^{(k)}$, so each of them is locally free. Its Chern classes are

$$
\lambda_j^{(k)}=c_j(\mathbb E^{(k)})\in A^j(\overline{\mathcal M},\mathbb Q),\qquad j\ge0.
$$

At an object with the monodromy $a_i$ at the $i$-th marking,

$$
\operatorname{rank}\mathbb E^{(k)}=g-1+\sum_{i=1}^n\Big\{\frac{ka_i}r\Big\}+\epsilon,
$$

where $\{t\}=t-\lfloor t\rfloor$ and $\epsilon$ is $1$ if $k$ annihilates the subgroup of $\mathbb Z_r$ that maps a connected component of $\mathcal P$ to itself, and $0$ otherwise. For $r=1$ the bundle $\mathbb E^{(0)}$ is the [Hodge bundle](../../stable-curves-and-deligne-mumford/hodge-bundle-on-mbar-gn.md).

## Depends on

- [Torsors under a cyclic group on stable twisted curves](cyclic-torsors-on-stable-twisted-curves.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](../../tautological-ring/lambda-classes-on-mbar-gn.md)
- [The Hodge bundle $\mathbb{E}$ on $\overline{\mathcal{M}}_{g,n}$](../../stable-curves-and-deligne-mumford/hodge-bundle-on-mbar-gn.md)
- [Rational Chow Group](../../../../../algebraic-stacks/chow-groups-of-stacks-and-intrinsic-normal-cones/stack-chow-groups/rational-chow-group.md)

## Proof depends on

- [The stack of cyclic torsors on twisted curves is smooth and proper](stack-of-cyclic-torsors-is-smooth-and-proper.md), for the flatness of $\pi$, through which the torsors on smooth curves are dense, and for the description of the torsors on a smooth curve
- [Relative dualizing sheaf on the universal stable curve](../../stable-curves-and-deligne-mumford/dualizing-sheaf-and-canonical-class-on-universal-curve.md), for the dualizing sheaf of a nodal curve as the sheaf of Rosenlicht differentials, and its compatibility with base change
- [Standard results of coherent cohomology on projective varieties](../../../../../birational-geometry/standard-results-of-coherent-cohomology.md), for the cohomology of the direct image under a finite morphism, Serre duality and the Riemann–Roch theorem on a smooth projective curve, and the finiteness of cohomology

## Expansion

First compare the bundles $\mathbb E^{(k)}$ with those of the cited paper, in particular whether the group acts there through the inverse as here, and whether the monodromy has the same orientation. A good expansion states the rank as a theorem of its own, and states and links the theorem on formal functions, the theorem on cohomology and base change for proper flat families, and duality on nodal curves, which its proof uses to show that $q_*\omega_q$ is locally free and compatible with base change.

## Sources

- P. Johnson, R. Pandharipande, and H.-H. Tseng, *Abelian Hurwitz–Hodge integrals*, Michigan Math. J. 60 (2011), pp. 171–198, [https://doi.org/10.1307/mmj/1301586310](https://doi.org/10.1307/mmj/1301586310), Theorem 1, for the Hodge classes of a character.
- The conventions and the rank in this form are derived here.
