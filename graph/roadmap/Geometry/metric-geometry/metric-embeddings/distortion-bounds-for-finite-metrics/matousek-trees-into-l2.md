# Matoušek: tree metrics embed into ℓ_2 with O(sqrt(log log n)) distortion

Every finite tree metric on n points embeds into Euclidean space with distortion at most a constant times the square root of log log(n + 2), matching Bourgain's lower bound for complete binary trees; analogous bounds hold for ℓ_p.

**Theorem (Matoušek, 1999).** For metric spaces $(X, d_X)$ and $(Y, d_Y)$ with $|X| \ge 2$, an injective map $f : X \to Y$ has *distortion* $\sup_{x \ne y} \frac{d_Y(f(x), f(y))}{d_X(x, y)} \cdot \sup_{x \ne y} \frac{d_X(x, y)}{d_Y(f(x), f(y))}$, and $c_Y(X)$ denotes the infimum of the distortions of the injective maps from $X$ to $Y$ ($+\infty$ if there are none); by convention every map from a space with at most one point has distortion $1$. A *tree metric* is the shortest-path metric $d_T$ on the vertex set of a finite connected tree $T$ whose edges carry positive real lengths. Logarithms are natural. There is an absolute constant $C$ such that every tree metric on $n \ge 2$ points satisfies

$$
c_{\ell_2}(V(T), d_T) \le C \sqrt{\log\log(n + 2)}.
$$

More generally, for every $1 < p < \infty$ there is a constant $C_p$ such that every tree metric on $n \ge 2$ points embeds into $\ell_p$ with distortion at most $C_p (\log\log(n + 2))^{\min\{1/2,\, 1/p\}}$. For $\ell_2$ the bound is tight up to the constant: by Bourgain's theorem the complete binary trees with $n$ vertices require distortion $\Omega(\sqrt{\log\log n})$.

## Expansion

The embedding is built from a decomposition of the edges of the tree into monotone paths (directed away from a root) such that every root-to-vertex path uses only $O(\log n)$ of them, for instance the heavy-path decomposition, where a new path starts at each light edge and contains this edge: the number of vertices below halves at every light edge. The paths may share endpoints; paths that are vertex-disjoint would leave out the light edges between them, and the ends of such an edge would get the same image. Each path is mapped isometrically onto a segment along its own coordinate direction, the directions being orthogonal; the image of a vertex is the sum of the displacements along the paths used by its root path. This crude version gives distortion $O(\sqrt{\log n})$, since the path between two vertices consists of $O(\log n)$ pieces. Matoušek's refinement uses weighted coordinates along the same kind of paths; that it yields $\sqrt{\log\log n}$ in $\ell_2$ and $(\log\log n)^{1/p}$ in $\ell_p$ for $p \ge 2$ is taken from the source. It does not follow by grouping the pieces of the crude version by the scale of their lengths: in the complete binary tree with unit edges a root path of light edges has $\Theta(\log n)$ pieces of equal length in orthogonal directions, and the crude map contracts it by a factor of order $\sqrt{\log n}$. The uniform convexity of the target (the parallelogram law in $\ell_2$, Clarkson-type inequalities in $\ell_p$) enters in the matching lower bounds.

For $1 < p < 2$ the bound follows from the $\ell_2$ case, because every finite subset of $\ell_2$ embeds isometrically into $\ell_p$; this explains the exponent $\min\{1/2, 1/p\}$. The constant $C$ is uniform over all trees and all edge lengths; the additive $2$ inside the double logarithm only makes the expression positive for small $n$.

Key unstated prerequisites needed before this node is ready for formalization:

- Distortion of an embedding of a finite metric space and the bound $c_{\ell_2}(X) \ge 1$
- Heavy-path (or caterpillar) decompositions of the edges of rooted trees
- Matoušek's weighted path coordinates and their distortion estimate; for the matching lower bounds the uniform convexity of $\ell_p$ ($1 < p < \infty$) and the parallelogram law
- Isometric embeddability of finite subsets of $\ell_2$ into $\ell_p$

## Depends on

- [Distortion of a metric embedding and the Euclidean dimension-reduction function](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-similarity-hashing/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/bi-lipschitz-distortion-of-metric-embeddings.md)
- [Tree metrics satisfy the four-point condition](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/four-point-condition-2.md)

## Proof depends on

- [Distortion of a metric embedding and the Euclidean dimension-reduction function](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-similarity-hashing/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/bi-lipschitz-distortion-of-metric-embeddings.md)
- [Tree metrics satisfy the four-point condition](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/four-point-condition-2.md)
- [Bourgain's distortion lower bound for complete binary trees](bourgain-binary-tree-distortion-lower-bound.md)

## Sources

- J. Matoušek, "On embedding trees into uniformly convex Banach spaces", *Israel Journal of Mathematics* 114 (1999), 221–237, [https://doi.org/10.1007/BF02785579](https://doi.org/10.1007/BF02785579) (main theorem, stated in the abstract and introduction).
