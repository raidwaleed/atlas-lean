# Spaces whose compact subsets are closed

A topological space is a *KC space* if each of its compact subsets is closed. Compact subsets are those for which every cover by open sets has a finite subcover; they are not assumed to be Hausdorff. A space is $T_1$ if each of its one-point subsets is closed.

1. Every KC space is $T_1$.
2. An infinite set whose closed subsets are the finite subsets and the whole set is $T_1$, but it is not a KC space.
3. An uncountable set whose closed subsets are the countable subsets, finite ones included, and the whole set is a KC space, but it is not Hausdorff.

## Expansion

One-point subsets are compact, which gives the first part. In the second part every subset is compact, because a nonempty open set leaves out only finitely many points, and there are infinite subsets other than the whole set. In the third part a countably infinite subset $D$ is not compact: for each $d \in D$ the complement of $D \setminus \{d\}$ is an open set that contains no other point of $D$. So an infinite set is not compact either, as it has such a subset $D$, which is closed. The compact subsets are therefore finite, and finite subsets are closed. Any two nonempty open subsets meet, as their complements are countable, so the space is not Hausdorff. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Wilansky for the spaces with closed compact subsets and their place between the $T_1$ and the Hausdorff axiom, compare the statement and the examples with it and give the place.

## Depends on

- [Compact space](../../../topological-spaces/compact-space.md)
- [Closed set](../../../topological-spaces/open-and-closed-sets/closed-set.md)
- [Hausdorff space](../../hausdorff-separation/hausdorff-space.md)

## Proof depends on

- [A closed subset of a compact space is compact](../../../compactness/closed-subset-compact.md)

## Related topics

- [A compact subset of a Hausdorff space is closed](../../hausdorff-separation/compact-in-hausdorff-closed.md)

## Sources

- A. Wilansky, *Between $T_1$ and $T_2$*, The American Mathematical Monthly 74 (1967), 261–266 (not read; unverified).
