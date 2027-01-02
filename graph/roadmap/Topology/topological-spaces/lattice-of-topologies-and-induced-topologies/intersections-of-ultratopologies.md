# Intersections of ultratopologies

Let $X$ be a set. For a point $x \in X$ and an [ultrafilter](../../../Order/filters/filter-bases/ultrafilters/ultrafilters.md) $\mathcal{U}$ on $X$ with $\{x\} \notin \mathcal{U}$, that is, not principal at $x$, let

$$\mathfrak{T}(x, \mathcal{U}) = \{ A \subseteq X : x \notin A \ \text{ or } \ A \in \mathcal{U} \}$$

be the corresponding [ultratopology](ultratopologies.md) on $X$.

Let $\tau$ be a [topology](../topological-space.md) on $X$, regarded as the set of its open sets. Then $\tau$ is the intersection of all ultratopologies on $X$ that contain $\tau$. Here the intersection of an empty family of topologies on $X$ is the set of all subsets of $X$, which is the discrete topology.

## Expansion

Let $A$ be a subset of $X$ that is not open for $\tau$. Then there is a point $x \in A$ such that $A$ is not a neighbourhood of $x$. So every neighbourhood of $x$ meets $X \setminus A$, and there is an ultrafilter $\mathcal{U}$ that contains all neighbourhoods of $x$ and the set $X \setminus A$. As $\{x\}$ is a subset of $A$, it is not in $\mathcal{U}$. The ultratopology $\mathfrak{T}(x, \mathcal{U})$ contains $\tau$, but it does not contain $A$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Fröhlich's article for the theorem that every topology is an intersection of ultratopologies, compare the statement with it and give the place.

## Depends on

- [Topological space](../topological-space.md)
- [Ultrafilters](../../../Order/filters/filter-bases/ultrafilters/ultrafilters.md)
- [Ultratopologies on a set](ultratopologies.md)

## Proof depends on

- [The neighbourhood filter of a point](../neighbourhood-filters-and-limits/the-neighbourhood-filter-of-a-point.md)
- [Ultrafilter lemma: every proper filter in a Boolean algebra extends to an ultrafilter](../../../Order/filters/ultrafilter-lemma.md)
- [The power set of a set X is a Boolean algebra under union, intersection and complement relative to X, with 0 = ∅ and 1 = X](../../../Order/lattices-boolean-algebras/power-set-boolean-algebra.md)

## Sources

- O. Fröhlich, "Das Halbordnungssystem der topologischen Räume auf einer Menge", *Mathematische Annalen* 156 (1964), 79–95 (not read; unverified).
