# Ultratopologies on a set

Let $X$ be a set. Order the [topologies](../topological-space.md) on $X$, which are sets of subsets of $X$, by inclusion; the discrete topology, in which all subsets are open, is the greatest one. An [ultrafilter](../../../Order/filters/filter-bases/ultrafilters/ultrafilters.md) on $X$ is a [filter](../../../Order/filters/filter-bases/filters-on-a-type/filters-on-a-type.md) of subsets of $X$ that does not contain the empty set and is maximal, with respect to inclusion, among such filters. It is *principal at* $x \in X$ if it consists of all subsets of $X$ that contain $x$.

For a point $x \in X$ and an ultrafilter $\mathcal{U}$ on $X$ that is not principal at $x$, put

$$\mathfrak{T}(x, \mathcal{U}) = \{ A \subseteq X : x \notin A \ \text{ or } \ A \in \mathcal{U} \}.$$

The sets $\mathfrak{T}(x, \mathcal{U})$ are called the *ultratopologies* on $X$; $\mathcal{U}$ may be principal at a point other than $x$.

Then every ultratopology is a topology on $X$, and the ultratopologies are exactly the maximal elements, with respect to inclusion, of the set of all topologies on $X$ that are not discrete. In other words, they are the coatoms of the lattice of all topologies on $X$.

## Expansion

The defining conditions of a filter show that $\mathfrak{T}(x, \mathcal{U})$ is a topology, and $\{x\}$ is not open in it, as $\mathcal{U}$ is not principal at $x$. If a set $A$ is added that is not open, then $x \in A$ and $X \setminus A \in \mathcal{U}$, so $B = (X \setminus A) \cup \{x\}$ is open and $A \cap B = \{x\}$; a topology that contains all these sets is discrete. Conversely, in a topology that is not discrete some set $\{x\}$ is not open. Then the neighbourhoods of $x$ and the set $X \setminus \{x\}$ belong to a common ultrafilter $\mathcal{U}$, and the topology is contained in $\mathfrak{T}(x, \mathcal{U})$; if it is maximal, the two are equal. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Fröhlich's article and in the one of Steiner for the description of the maximal topologies that are not discrete, compare the statement with it, in particular the condition on the ultrafilter, and give the place.

## Depends on

- [Topological space](../topological-space.md)
- [Filters on a type](../../../Order/filters/filter-bases/filters-on-a-type/filters-on-a-type.md)
- [Ultrafilters](../../../Order/filters/filter-bases/ultrafilters/ultrafilters.md)

## Proof depends on

- [The neighbourhood filter of a point](../neighbourhood-filters-and-limits/the-neighbourhood-filter-of-a-point.md)
- [Ultrafilter lemma: every proper filter in a Boolean algebra extends to an ultrafilter](../../../Order/filters/ultrafilter-lemma.md)
- [The power set of a set X is a Boolean algebra under union, intersection and complement relative to X, with 0 = ∅ and 1 = X](../../../Order/lattices-boolean-algebras/power-set-boolean-algebra.md)
- [A filter of a Boolean algebra is an ultrafilter iff for each element a it contains exactly one of a and its complement a'](../../../Order/filters/ultrafilter-complement-characterization.md)

## Related topics

- [Intersections of ultratopologies](intersections-of-ultratopologies.md)

## Sources

- O. Fröhlich, "Das Halbordnungssystem der topologischen Räume auf einer Menge", *Mathematische Annalen* 156 (1964), 79–95 (not read; unverified).
- A. K. Steiner, "The lattice of topologies: structure and complementation", *Transactions of the American Mathematical Society* 122 (1966), 379–398 (not read; unverified).
