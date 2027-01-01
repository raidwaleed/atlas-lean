# Holomorphic convexity for relatively compact sets

Let $n$ be a nonnegative integer and $U$ a nonempty connected open subset of $\mathbb C^n$.
Write $K\Subset U$ if the closure of $K$ in $\mathbb C^n$ is compact and contained in $U$.

The domain $U$ is **holomorphically convex** if every $K\Subset U$ satisfies
$\widehat K_U\Subset U$. Here $\widehat K_U$ consists of the points $z\in U$ such that
$|f(z)|\le\sup_{w\in K}|f(w)|$ for every holomorphic $f:U\to\mathbb C$.
The test includes sets that are not closed. For the empty set the supremum of moduli
is zero and the hull is empty.

Equivalently, $U$ is holomorphically convex if and only if $\widehat K_U$ is compact for every
nonempty compact set $K\subseteq U$. Indeed, the hull is an intersection of sets
$\{z\in U:|f(z)|\le\sup_{w\in K}|f(w)|\}$, which are closed in $U$. So it is closed in $U$, and
$\widehat K_U\Subset U$ holds exactly when $\widehat K_U$ is compact. A nonempty $K\Subset U$ has
the same hull as its closure, because $|f|$ has the same supremum on both for every holomorphic $f$.

## Depends on

- [Holomorphic hull relative to a domain](relative-holomorphic-hull.md)
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Connected sets](../../../../../Topology/general-topology/connectedness/connected-sets/connected-sets.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

None.

## Sources

- [Definition 2.6.1, p. 98](README.md#sources).
