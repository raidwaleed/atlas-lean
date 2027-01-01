# Menger's criterion for embeddings in Euclidean space

Let $n \ge 0$ be an integer, and let $(X, d)$ be a [metric space](../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md), finite or infinite. For a subset $Y \subseteq X$ an *isometric embedding* of $Y$ in $\mathbb{R}^n$ is a map $f \colon Y \to \mathbb{R}^n$ with $|f(x) - f(y)| = d(x, y)$ for all $x, y \in Y$, where $|\cdot|$ is the Euclidean norm; $\mathbb{R}^0$ is a single point.

There is an isometric embedding of $X$ in $\mathbb{R}^n$ if and only if there is an isometric embedding in $\mathbb{R}^n$ of every subset of $X$ with at most $n + 3$ elements.

## Expansion

Let all subsets with at most $n + 3$ elements have embeddings, and let $X$ be nonempty. Take the largest $r \le n$ for which there are $r + 1$ points $p_0, \dots, p_r$ in $X$ that have an embedding with affinely independent images $q_0, \dots, q_r$, and let $A$ be the affine subspace spanned by these images. For $x \in X$ the set of the points $p_i$ and $x$ has an embedding, and after an isometry of $\mathbb{R}^n$ it maps $p_i$ to $q_i$ for every $i$. By the choice of $r$ it maps $x$ into $A$, and the image $f(x)$ is determined by its distances from the points $q_i$. For $x, y \in X$ the set of the points $p_i$, $x$ and $y$ has at most $n + 3$ elements; after an isometry its embedding maps $p_i$ to $q_i$, $x$ to $f(x)$ and $y$ to $f(y)$. So $|f(x) - f(y)| = d(x, y)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Menger's article and in Blumenthal's book for the theorem on the congruence of a metric space with a subset of a Euclidean space, compare the statement with them, in particular the number of points, and give the places.

## Depends on

- [Separation by a finite real distance](../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md)

## Proof depends on

None.

## Related topics

- [Schoenberg's Euclidean distance matrix theorem](../metric-embeddings/schoenberg-euclidean-distance-matrix-theorem.md), for finitely many points

## Sources

- K. Menger, “Untersuchungen über allgemeine Metrik”, *Mathematische Annalen* 100 (1928), 75–163 (not read; unverified).
- L. M. Blumenthal, *Theory and Applications of Distance Geometry*, Oxford University Press, 1953 (not read; unverified).
