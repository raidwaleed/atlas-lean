# Barnette's conjecture on Hamiltonian cycles in cubic bipartite planar graphs, as a statement

This is the statement that every finite simple graph $G$ that is 3-regular (every vertex has exactly three neighbours), bipartite, [planar](crossing-free-plane-embedding.md) and [3-vertex-connected](../../paths-cycles-connectivity/connectivity-cuts-and-menger/vertex-connectivity/is-vertex-connected.md) (the case $k=3$) has a [Hamiltonian cycle](../../paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-cycle.md): a single closed walk that is a cycle through every vertex exactly once, not merely a spanning subgraph all of whose vertices have degree two.

This is Barnette's conjecture, which Alt, Payne, Schmidt and Wood (2016, p. 355) state and attribute to Barnette (1969). As of 12 December 2026, a proof has been claimed in an OpenAI preprint, *Paired states and Hamiltonian cycles in cubic bipartite planar graphs* (September 24, 2026), Theorem 1.1. OpenAI's formal development states the result as well (not read; unverified).

## Depends on

- [Crossing-free plane embedding and planar graphs](crossing-free-plane-embedding.md)
- [$k$-vertex-connected graph](../../paths-cycles-connectivity/connectivity-cuts-and-menger/vertex-connectivity/is-vertex-connected.md)
- [Hamiltonian cycle of a finite simple graph](../../paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-cycle.md)

## Expansion

Separate the exact-dual bridge: a connected finite simple graph with the stated plane embedding has a network realization and a finite exact dual on the same edge labels. Also separate the connectivity bridge: in a network on at least five vertices whose realization remains connected after at most two vertex deletions, every cut of a nonempty proper vertex set has at least three edges. The finite cubic bipartite graphs here meet the order condition.

Prove the matching theorem for a finite simple cubic network with that exact dual, three-edge connectivity, and a proper two-coloring of its vertices. For every prescribed edge there exists a perfect matching containing it whose edge complement, on the same vertex set, is connected. Establish this by induction across nontrivial three-edge cuts; the colored dual and its triangles enter in the case without such a cut. This matching theorem is separate from the final deduction that its connected spanning two-regular complement is a Hamiltonian cycle.

## Proof outline

Bridge the Arc/Walk model to the established native graph APIs, and formalize the reductions and cycle-lifting separately. Preserve connectivity after two deletions and distinguish an arbitrary 2-factor from a Hamiltonian one.

## Sources

- H. Alt, M. S. Payne, J. M. Schmidt and D. R. Wood, *Thoughts on Barnette's conjecture*, Australasian Journal of Combinatorics 64(2) (2016), 354–365, p. 355, where the conjecture is credited to D. W. Barnette, Conjecture 5, in W. T. Tutte, ed., *Recent Progress in Combinatorics*, Proc. 3rd Waterloo Conf. Combinatorics, vol. 3 (1969), p. 343 (as cited there).
- OpenAI's formal development: claimed statement of the result (not read; unverified).
- OpenAI, *Paired states and Hamiltonian cycles in cubic bipartite planar graphs* (September 24, 2026), Theorem 1.1 (not read; unverified). The source is an unrefereed preprint.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
