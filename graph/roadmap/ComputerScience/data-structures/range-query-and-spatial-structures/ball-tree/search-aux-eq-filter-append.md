# Exactness of accumulating search on a valid ball tree

Let $d \in \mathbb{N}$, possibly zero, and let $T$ be a [ball tree](ball-tree.md) over
$\mathbb{Z}^d$, possibly empty. Write $\delta(x,y)$ for the
[squared Euclidean distance](dist-sq.md) between points $x$ and $y$, with the empty sum
interpreted as zero. Assume the [bounding-sphere invariant](valid.md): at every internal
node with center $c$ and squared-radius bound $b$, each leaf point $p$ below that node
satisfies $\delta(c,p) \le b$.

Let $q \in \mathbb{Z}^d$ be a query point, $r \in \mathbb{N}$ a squared radius (possibly
zero), and $A$ any list of points in $\mathbb{Z}^d$. With $A$ as accumulator, the
[accumulating search](search-aux.md) $S(T,q,r,A)$ returns exactly the following list:
the entries $p$ of the [point list of the tree](to-list.md) satisfying $\delta(q,p) \le r$,
in left-to-right leaf order with all repetitions, followed by the entire list $A$ unchanged.

The pruning step in the proof uses the
[relaxed triangle inequality for squared distance](dist-sq-le-two-mul.md) and
[symmetry of squared distance](dist-sq-comm.md).

For the [search with an empty accumulator](search.md), see
[its exactness theorem](search-eq-filter.md).
