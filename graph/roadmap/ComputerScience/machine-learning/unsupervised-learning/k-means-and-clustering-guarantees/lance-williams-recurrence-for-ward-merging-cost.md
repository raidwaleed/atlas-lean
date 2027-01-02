# Lance–Williams recurrence for Ward's merging cost

Let $(x_i)_{i \in I}$ be a family of points of a real inner product space. For a nonempty finite set $A \subseteq I$ let $|A|$ be its number of elements and $\mu_A = \frac{1}{|A|} \sum_{i \in A} x_i$ its [centroid](../k-means-clustering/centroid.md). For disjoint nonempty finite sets $A, B \subseteq I$, Ward's cost of merging $A$ and $B$ is

$$\Delta(A, B) = \sum_{i \in A \cup B} \|x_i - \mu_{A \cup B}\|^2 - \sum_{i \in A} \|x_i - \mu_A\|^2 - \sum_{i \in B} \|x_i - \mu_B\|^2 ,$$

the increase of the sum of the squared distances of the points to the centroids of their clusters.

Then, for all pairwise disjoint nonempty finite sets $A, B, C \subseteq I$,

$$\Delta(A \cup B, C) = \frac{(|A| + |C|) \, \Delta(A, C) + (|B| + |C|) \, \Delta(B, C) - |C| \, \Delta(A, B)}{|A| + |B| + |C|} .$$

So, after a merge, the costs of the new cluster follow from the costs before it and the sizes of the clusters, without the points themselves.

## Remarks

For average linkage the corresponding recurrence is the [size-weighted average of the two old values](../../../../Biology/phylogenetics/splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/avg-dist-union-left.md), without a term for the pair that is merged.

## Expansion

The identity for the sum of squared distances about the centroid gives

$$\Delta(A, B) = \frac{|A| \, |B|}{|A| + |B|} \, \|\mu_A - \mu_B\|^2 .$$

The centroid of $A \cup B$ is the average of $\mu_A$ and $\mu_B$ with weights proportional to $|A|$ and $|B|$, so that $\|\mu_{A \cup B} - \mu_C\|^2$ equals the average of $\|\mu_A - \mu_C\|^2$ and $\|\mu_B - \mu_C\|^2$ with the same weights, minus $|A| \, |B| \, \|\mu_A - \mu_B\|^2 / (|A| + |B|)^2$. Put this into the formula for $\Delta(A \cup B, C)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Lance and Williams for the recurrence and its coefficients, and in Ward's article for the merging cost, compare the statement with them and give the places.

## Depends on

- [Centroid](../k-means-clustering/centroid.md)

## Proof depends on

- [Sum of squared distances about the centroid](../k-means-clustering/sum-sq-eq.md)

## Sources

- G. N. Lance and W. T. Williams, "A general theory of classificatory sorting strategies: 1. Hierarchical systems", *The Computer Journal* 9 (1967), 373–380 (not read; unverified).
- J. H. Ward, "Hierarchical grouping to optimize an objective function", *Journal of the American Statistical Association* 58 (1963), 236–244 (not read; unverified).
