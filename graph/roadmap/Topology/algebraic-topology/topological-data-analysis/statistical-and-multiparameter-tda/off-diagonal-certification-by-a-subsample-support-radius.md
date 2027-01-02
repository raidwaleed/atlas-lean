# Off-diagonal certification by a subsample support radius

Let $D\ge 1$ be an integer, $M$ a nonempty compact subset of a closed cube
$Q\subset\mathbb R^D$ and $S$ a nonempty finite subset of $M$.
Fix a field and a homological degree $k\ge 0$. For $A=S,M$ use the persistence
diagram $D_A$ of the closed sublevel sets of $x\mapsto\operatorname{dist}(x,A)$
on $Q$. Equivalently, use the ambient closed Euclidean offsets. For $S$ only,
the ambient Čech filtration at the same ball radii gives the same diagram.

Use undecorated birth-death pairs with multiplicities. A partial matching
pairs occurrences one-to-one. Its cost is the supremum of the $L^\infty$
endpoint distances of the pairs and the distances of all unmatched
occurrences on either side to the diagonal, with empty cost zero. A finite
bar $(u,v)$ has diagonal distance $(v-u)/2$. Infinite deaths must pair with
infinite deaths for finite cost, and then only the birth times are compared.
The bottleneck distance $d_B$ is the infimum of these costs.

For every finite $r\ge0$ with $d_B(D_S,D_M)\le r$, a single matching of cost
at most $r$ pairs all occurrences in $D_S$ at distance strictly greater than
$r$ from the diagonal with distinct off-diagonal occurrences of $D_M$ within
$r$. The cost bound permits an unmatched occurrence to have diagonal distance
exactly $r$. The conclusion concerns the offset filtration, not the existence
of a homology class at radius zero.

For the statistical application let $X_1,\ldots,X_n$ be independent
observations from a Borel probability law $P$ with support $M$. Write
$S_n=\{X_1,\ldots,X_n\}$ and $D_n=D_{S_n}$. Almost surely $S_n\subseteq M$.
Fix $0\lt\alpha\lt1$. For integers $1\le b_n\le n$ with $b_n\to\infty$ and
$b_n=o(n/\log n)$, conditionally on the observations choose $I$ uniformly
among the subsets of $b_n$ distinct indices. Let $S_I=\{X_i:i\in I\}$.
For the Euclidean Hausdorff distance $d_H$, take the conditional
$(1-\alpha)$-quantile and radius

$$
q_n=\min\{t\ge0:\Pr(d_H(S_I,S_n)>t\mid X_1,\ldots,X_n)\le\alpha\},
\qquad r_n=2q_n.
$$

If the Hausdorff excess probability satisfies
$\Pr\{d_H(S_n,M)>r_n\}\le\alpha+O((b_n/n)^{1/4})$ for all sufficiently large
$n$, then the closed bottleneck ball centered at $D_n$ satisfies

$$
\liminf_{n\to\infty}\Pr\{d_B(D_n,D_M)\le r_n\}\ge1-\alpha.
$$

On coverage the matching assertion applies with $S=S_n$ and $r=r_n$.
The manifold case uses the [subsampling bound](subsampling-radius-for-support-diagrams.md)
for the excess probability under the [noiseless manifold sampling conditions](noiseless-manifold-sampling-conditions.md),
including local mass regularity and $\rho>0$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Noiseless manifold sampling conditions](noiseless-manifold-sampling-conditions.md)
- [Empirical measure of a sample](../../../../Probability/large-deviations/sanov-s-theorem/sample-empirical-measure.md): use the list of distances indexed by all subsets of size $b_n$.
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Hausdorff metric on nonempty compact sets](../../../metric-spaces/hausdorff-distance-between-sets/metric-on-nonempty-compacts.md)
- [Ambient Čech complex](../persistence-stability-and-filtrations/ambient-cech-complex.md)
- [Bottleneck distance for finite barcodes](../persistence-modules-and-barcodes/bottleneck-dist.md)
- [Bottleneck distance for q-tame persistence modules](../persistence-stability-and-filtrations/interleaving-distance-and-isometry-theorem.md)
- [Matching with a prescribed tolerance](../persistence-modules-and-barcodes/is-matching.md)
- [Distance of a persistence bar to the diagonal](../persistence-modules-and-barcodes/dist-to-diagonal.md)
- [Bottleneck cost of a matching](../persistence-modules-and-barcodes/cost.md)

## Proof depends on

- [Clipping a compact offset filtration to its observation cube](clipping-a-compact-offset-filtration-to-its-observation-cube.md)
- [Homotopy invariance with coefficients](../../homology-cohomology/singular-homology/relative-homology-coefficients-homotopy-invariance.md)
- [Homotopy equivalence of ambient Čech and alpha filtrations](../persistence-stability-and-filtrations/cech-alpha-homotopy-equivalence.md)
- [The distance to a set is 1-Lipschitz](../../../metric-spaces/distance-to-a-set.md)
- [Finite rank between distinct sublevels](finite-rank-between-sublevels.md)
- [Sublevel-set persistence bottleneck stability](../persistence-stability-and-filtrations/sublevel-set-bottleneck-stability.md)
- [Hausdorff control of support diagrams](hausdorff-control-of-support-diagrams.md)
- [Subsampling radius for support diagrams](subsampling-radius-for-support-diagrams.md)

## Expansion

Separate the conditional quantile calculation from attainment of a matching
at the closed radius. Keep multiplicities and infinite deaths in the latter.

## Sources

- B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, [*Confidence sets for persistence diagrams*](https://arxiv.org/pdf/1303.7117v3), *The Annals of Statistics* 42 (2014), electronic reprint arXiv:1303.7117v3, §4, (9)–(14), pp. 9–11 (not read; unverified), for the confidence ball, diagonal criterion and manifold subsampling.
- B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, [Confidence sets for persistence diagrams](https://doi.org/10.1214/14-AOS1252), *The Annals of Statistics* 42 (2014), 2301–2339 (not read; unverified), original journal pagination.
- F. Chazal, V. de Silva, M. Glisse, and S. Oudot, [*The structure and stability of persistence modules*](https://arxiv.org/pdf/1207.3674v3), arXiv:1207.3674v3 (2013), Theorem 2.22, p. 36 (not read; unverified), the matching definition on p. 53 (not read; unverified), and Theorem 4.10, pp. 57–58 (not read; unverified), for locally finite diagrams. The simultaneous certification at the subsampling radius is derived here.
