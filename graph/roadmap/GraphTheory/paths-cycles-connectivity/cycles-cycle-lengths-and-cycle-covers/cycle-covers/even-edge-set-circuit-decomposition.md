# Circuit decomposition of an even edge set

Let $G$ be a finite loopless multigraph and $F$ a subset of its edges. Suppose every vertex has even degree in the multigraph obtained by keeping all vertices and just the edges in $F$. Parallel edges count separately.

Then $F$ is a disjoint union of finitely many circuits of $G$. Each part is a nonempty even edge set with no proper nonempty even subset. The parts may share vertices but not edges. For $F = \varnothing$ the partition has no parts.

## Depends on

- [Edge-indexed multigraph](../../eulerian-circuits/edge-indexed-multigraph.md)
- [Degree in an edge-indexed multigraph](../../eulerian-circuits/degree.md)
- [Circuits and double covers of finite loopless multigraphs](loopless-multigraph-circuit-cover.md)

## Proof depends on

- [Degree counts incident edges](../../eulerian-circuits/filter-inc-card.md): to compare the degrees before and after removing a circuit.

## Expansion

- Establish the partition for edge-indexed multigraphs, including circuits of two parallel edges and vertices of even degree greater than two. Link a proof that removing a circuit leaves an even edge set and that successive removals exhaust the set.
- Source-check: verify whether Veblen covers this multigraph statement. A decomposition for simple graphs of degrees zero and two does not suffice.

## Sources

- Historical reference for decomposition by even incidence: Oswald Veblen, *An application of modular equations in analysis situs*, Annals of Mathematics (2) 14 (1912), 86–94, §3, pp. 87–88 (not read; unverified).
