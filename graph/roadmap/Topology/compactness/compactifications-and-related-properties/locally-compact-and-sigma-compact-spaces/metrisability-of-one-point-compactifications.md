# Metrisability of one-point compactifications

Let $X$ be a second-countable Hausdorff space, which may be empty, in which every point has a compact neighbourhood. Let $X^+ = X \cup \{\infty\}$ be its one-point compactification, where $\infty$ is a new point: a subset $U$ of $X^+$ is open if $U \cap X$ is open in $X$ and, in case $\infty \in U$, the set $X \setminus U$ is compact. If $X$ is compact, then $\infty$ is an isolated point of $X^+$.

Then there is a metric on $X^+$ that induces the topology of $X^+$.

## Expansion

The space $X^+$ is compact, and it is Hausdorff because $X$ is Hausdorff and every point of $X$ has a compact neighbourhood. It is also second countable. To see this, take a countable base of $X$ whose members have compact closures in $X$, and add to it the complements in $X^+$ of the closures in $X$ of all finite unions of its members. If $U$ is an open set that contains $\infty$, then the compact set $X \setminus U$ is covered by finitely many members of the base. The complement of the closure of their union is one of the added sets, and it contains $\infty$ and is contained in $U$. Every compact Hausdorff space is regular, so Urysohn's metrisation theorem gives the metric. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the books of Engelking and Kechris for the metrisability of the one-point compactification, compare the statement and the separation that is assumed with them and give the places.

## Depends on

- [Hausdorff space](../../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Second-countable topological space](../../../topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md)
- [Compact subset](../../compact-subsets/compact-subset.md)
- [Open sets in the one-point compactification](../../one-point-compactification/open-sets-after-adjoining-infinity.md)

## Proof depends on

- [Second countability and regular separation give a metric](../../../metric-spaces/urysohn-s-metrization-theorem/second-countability-and-regular-separation-give.md)
- [In a Hausdorff space a compact set and a point outside it have disjoint open neighbourhoods](../../../general-topology/hausdorff-separation/compact-point-separation-hausdorff.md)
- [A compact subset of a Hausdorff space is closed](../../../general-topology/hausdorff-separation/compact-in-hausdorff-closed.md)
- [A closed subset of a compact space is compact](../../closed-subset-compact.md)

## Sources

- R. Engelking, *General Topology*, revised and completed edition, Heldermann Verlag, 1989 (not read; unverified).
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer-Verlag, 1995 (not read; unverified).
