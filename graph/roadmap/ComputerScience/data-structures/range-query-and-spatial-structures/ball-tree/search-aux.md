# Accumulating ball-tree search

Let $d \in \mathbb{N}$, possibly zero, and let $T$ be a [ball tree](ball-tree.md) over
$\mathbb{Z}^d$. Write $\delta(x,y)$ for the [squared Euclidean distance](dist-sq.md)
between points $x$ and $y$, with the empty sum interpreted as zero. For a query point
$q \in \mathbb{Z}^d$, a squared radius $r \in \mathbb{N}$ (possibly zero) and an arbitrary
list $A$ of points in $\mathbb{Z}^d$ as accumulator, the following rules define the
accumulating search $S(T,q,r,A)$ without assuming the [bounding-sphere invariant](valid.md).

- An empty tree returns $A$.
- A leaf holding $p$ returns $p$ followed by $A$ if $\delta(q,p) \le r$, and $A$ otherwise.
- At a node with center $c$, squared-radius bound $b \in \mathbb{N}$, left child $L$ and
  right child $R$, return $A$ if $2(b+r) < \delta(c,q)$. Otherwise, including equality,
  return $S(L,q,r,S(R,q,r,A))$.

See [Exactness of accumulating search on a valid ball tree](search-aux-eq-filter-append.md).
