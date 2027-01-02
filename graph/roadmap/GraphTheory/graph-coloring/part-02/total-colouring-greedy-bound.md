# Total colourings and the greedy bound

Let $G$ be a finite simple graph with vertex set $V$ and edge set $E$, both possibly empty. A *total colouring* of $G$ with the colours of a set $C$ is a map from the disjoint union of $V$ and $E$ to $C$ such that

- any two adjacent vertices have different colours,
- any two different edges with a common vertex have different colours,
- every edge has a colour different from the colours of its two ends.

Let $\Delta$ be the maximum degree of $G$, with $\Delta = 0$ if $G$ has no vertex. Then $G$ has a total colouring with $2 \Delta + 1$ colours.

## Expansion

Colour the vertices and the edges one after the other, in any order. A vertex has at most $\Delta$ neighbours and lies on at most $\Delta$ edges. An edge has two ends, and at each of them there are at most $\Delta - 1$ other edges. So for each vertex and each edge at most $2 \Delta$ colours are excluded by the vertices and edges that have been coloured before, and one of the $2 \Delta + 1$ colours can be used. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the survey of Vizing for total colourings and for the number of colours that is always enough, compare the definition and the statement with it and give the place.

## Depends on

- [Proper edge coloring](../edge-colorings/edge-coloring/is-proper-edge-coloring.md)
- [A coloring as a homomorphism to a complete graph](../proper-vertex-colorings-of-simple-graphs/a-coloring-as-a-homomorphism-to-a-complete-graph.md)

## Proof depends on

None.

## Related topics

- [Vizing's theorem](../edge-colorings/edge-coloring/vizing.md)

## Sources

- V. G. Vizing, "Some unsolved problems in graph theory", *Russian Mathematical Surveys* 23 (1968), 125–141 (not read; unverified).
