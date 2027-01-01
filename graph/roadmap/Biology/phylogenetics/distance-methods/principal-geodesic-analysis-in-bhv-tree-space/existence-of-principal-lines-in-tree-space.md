# Existence of principal lines in tree space

**Setting.** Let $\mathcal T_O$ be the Billera–Holmes–Vogtmann (BHV) space of unrooted metric phylogenetic trees on a fixed taxon set $O$: each fully resolved topology $t$ contributes a nonnegative orthant $Q_t$ whose coordinates are the internal branch lengths, orthants are glued along faces where branch lengths vanish, pendant branch lengths contribute a common Euclidean factor, and $d$ is the induced geodesic (path-length) metric. $\mathcal T_O$ is a complete CAT(0) space, so any two trees are joined by a unique geodesic, and locally geodesic paths are globally geodesic.

A path $\Gamma \subset \mathcal T_O$ is a *$\mathcal T_O$-line* if every sub-path of $\Gamma$ is the geodesic between its endpoints and $\Gamma$ extends to infinity in both directions. Every geodesic segment extends (not necessarily uniquely) to a $\mathcal T_O$-line.

**Proposition 2.2 (principal lines exist).** Let $x_0, x_1, \dots, x_n \in \mathcal T_O$, and for a line $L$ through $x_0$ let $y_i$ be the [projection](projection-of-a-tree-onto-a-tree-space-line.md) of $x_i$ onto $L$. Define

$$ f_\parallel(L) = \sum_{i=1}^n d(x_0, y_i)^2, \qquad f_\perp(L) = \sum_{i=1}^n d(x_i, y_i)^2 . $$

Then some $\mathcal T_O$-line through $x_0$ maximizes $f_\parallel$, and some $\mathcal T_O$-line through $x_0$ minimizes $f_\perp$. The optimizer need not be unique: a geodesic can admit several extensions to a line, and isotropic data have many optimal directions, as in Euclidean PCA.

## Depends on

- [Tree Space](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space.md), for the BHV space of trees
- [Bhv Dist](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/bhv-dist.md), for the metric $d$ in $f_\parallel$ and $f_\perp$
- [Is Geodesic](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/is-geodesic.md), for the geodesic sub-paths of a $\mathcal T_O$-line
- [Projection of a tree onto a tree-space line](projection-of-a-tree-onto-a-tree-space-line.md), for the projections $y_i$

## Proof depends on

- [The space of phylogenetic trees is CAT(0)](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-is-cat0.md)
- [Geodesics in tree space are unique](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space-geodesic-unique.md)

## Expansion

For Proposition 2.2, set $R = \max_i d(x_0, x_i)$; all projections lie within distance $R$ of $x_0$, so both objectives depend on a line only through its pair of points $(z, z')$ at distance $R$ from $x_0$, which are *antipodal* ($d(z, z') = 2R$). Antipodal pairs form a closed, hence compact, subset of $S_R \times S_R$ for the sphere $S_R$ of radius $R$ about $x_0$, so continuous objectives attain their optima there, and the optimal geodesic extends to a line. In practice $x_0$ is a Fréchet mean (centroid) of the sample, geodesic distances are computed with the polynomial-time Owen–Provan algorithm, and the optimal line is searched for by greedy or Monte Carlo moves through the orthant structure; maximizing $f_\parallel$ was found to recover principal directions more reliably than minimizing $f_\perp$, which unlike the Euclidean case are not equivalent objectives.

## Sources

- Tom M. W. Nye, "Principal components analysis in the space of phylogenetic trees", Annals of Statistics 39(5) (2011); arXiv:1202.5132, Section 1 (geometry of tree space), Section 2.1 (Definition 1, Proposition 2.2), Sections 2.2–2.6 (centroids, projection, optimization) (not read; unverified). <https://doi.org/10.48550/arXiv.1202.5132>. Published version: The Annals of Statistics 39(5) (2011), 2716–2739, <https://doi.org/10.1214/11-aos915>; locators above refer to the arXiv version.
