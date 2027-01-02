# Simultaneous unboundedness for countably many operator families

Let $X$ be a real or complex Banach space. For each $m\ge1$ let $Y_m$ be a normed space over the same field and let $\mathcal T_m$ be a family of [bounded linear operators](../bounded-linear-operator.md) from $X$ to $Y_m$ whose operator norms have no finite upper bound. Then the vectors witnessing unboundedness in **every** family form a dense [$G_\delta$ subset](../../../../../Topology/descriptive-set-theory/countable-intersections-of-open-sets-and-meagre/countable-intersections-of-open-sets.md) of $X$:

$$
\{x\in X:\ \sup_{T\in\mathcal T_m}\|Tx\|=\infty\text{ for every }m\ge1\}.
$$

Moreover, let $(T_{m,n})_{n\ge1}$ be, for each $m\ge1$, a sequence of bounded linear operators from $X$ to $Y_m$, and let $r_{m,n}>0$ be real numbers such that for each $m$ the numbers $\|T_{m,n}\|/r_{m,n}$, $n\ge1$, have no finite upper bound. Then the vectors $x$ with $\limsup_{n\to\infty}\|T_{m,n}x\|/r_{m,n}=\infty$ for every $m\ge1$ form a dense $G_\delta$ subset of $X$.

The countability condition is on the collection of families, not on the operators within any one family. See [On the scalar field, two operator rows with unbounded norms can have no common subsequence of divergence, and in a Banach space of dimension at least two, uncountably many families with unbounded norms can have no common vector of unboundedness](limits-of-simultaneous-unboundedness.md) for examples.

## Remarks

For a vector $x$ with $\limsup_{n\to\infty}\|T_{m,n}x\|/r_{m,n}=\infty$ for every $m\ge1$ there need not be a common subsequence of indices for different rows, that is, indices $n_1<n_2<\cdots$ with $\|T_{m,n_j}x\|/r_{m,n_j}\to\infty$ for each of these rows $m$. The countability of the collection of families cannot in general be removed. This is not part of the formal statement.

## Proof sketch

For each $m$ and each natural number $k$ the set $\{x:\sup_{T\in\mathcal T_m}\|Tx\|>k\}$ is open and dense, see [For a family of bounded linear operators on a normed space with unbounded operator norms, each set where the pointwise supremum exceeds a given level is open and dense](unboundedness-sets-of-an-operator-family-are-open-and-dense.md). The set in the first statement is the intersection of these countably many sets, so it is a $G_\delta$ set, and it is dense by the [Baire category theorem for completely pseudometrizable spaces](../../../../../Topology/general-topology/baire-category-theorem.md). For the second statement apply the first one to the families $\{r_{m,n}^{-1}T_{m,n}:n\ge1\}$: a sequence of real numbers has $\limsup$ equal to $+\infty$ exactly when it has no finite upper bound.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=51), AMS Graduate Studies in Mathematics 157 (2014), §0.7, printed p. 39, for the setting: families of bounded linear operators and the operator norms of their members.
- S. Banach and H. Steinhaus, *Sur le principe de la condensation de singularités* (1927), Théorème I, pp. 54–55, with Lemmas 1 and 3, pp. 52–53, for simultaneous divergence in the limsup sense. For arbitrary families, W. Rudin, *Real and Complex Analysis*, 3rd ed., Theorem 5.8 and proof, pp. 98–99, with the corollary to Theorem 5.6, p. 97, give the dense countable intersection.
