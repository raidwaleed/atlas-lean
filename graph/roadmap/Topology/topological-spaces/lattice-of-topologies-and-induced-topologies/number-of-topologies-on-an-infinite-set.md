# The number of topologies on an infinite set

Let $X$ be an infinite set of [cardinality](../../../SetTheory/cardinal-arithmetic/cardinal-numbers-and-cardinality/cardinals-as-types-up-to-bijection.md) $\kappa$. Two [topologies](../topological-space.md) on $X$ are counted as different if they are different as sets of open sets, even if the two spaces are homeomorphic. Then the set of all topologies on $X$ has cardinality

$$2^{2^{\kappa}}.$$

## Expansion

A topology on $X$ is a set of subsets of $X$, so there are at most $2^{2^{\kappa}}$ topologies. Conversely, by a theorem of Pospíšil there are $2^{2^{\kappa}}$ ultrafilters on $X$. Fix a point $x \in X$. For an ultrafilter $\mathcal{U}$ on $X$ that does not contain $\{x\}$ the sets $A \subseteq X$ with $x \notin A$ or $A \in \mathcal{U}$ are the open sets of a topology, and $\mathcal{U}$ can be recovered from it, since $A \in \mathcal{U}$ if and only if $A \cup \{x\}$ is open. Only one ultrafilter on $X$ contains $\{x\}$, so there are at least $2^{2^{\kappa}}$ topologies. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Fröhlich's article and in the survey of Larson and Andima for the number of topologies on an infinite set, compare the statement with it and give the place.

## Depends on

- [Topological space](../topological-space.md)
- [Cardinals as types up to bijection](../../../SetTheory/cardinal-arithmetic/cardinal-numbers-and-cardinality/cardinals-as-types-up-to-bijection.md)

## Proof depends on

- [Ultrafilters](../../../Order/filters/filter-bases/ultrafilters/ultrafilters.md)
- [Ultratopologies on a set](ultratopologies.md)
- [A filter of a Boolean algebra is an ultrafilter iff for each element a it contains exactly one of a and its complement a'](../../../Order/filters/ultrafilter-complement-characterization.md)
- [Schröder–Bernstein theorem](../../../SetTheory/cardinal-arithmetic/cantor-schr-der-bernstein-theorem/schroeder-bernstein.md)

## Sources

- O. Fröhlich, "Das Halbordnungssystem der topologischen Räume auf einer Menge", *Mathematische Annalen* 156 (1964), 79–95 (not read; unverified).
- B. Pospíšil, "Remark on bicompact spaces", *Annals of Mathematics* 38 (1937), 845–846, for the number of ultrafilters (not read; unverified).
- R. E. Larson and S. J. Andima, "The lattice of topologies: a survey", *Rocky Mountain Journal of Mathematics* 5 (1975), 177–198 (not read; unverified).
