# Cycle double cover from a nowhere-zero flow on a cubic expansion

The statement that, for every finite loopless multigraph $G$ and every rotation system $R$ of $G$, if the cubic expansion of $G$ using $R$ carries a nowhere-zero $\Gamma$-flow, where $\Gamma = (\mathbb{Z}/2\mathbb{Z})^3$, then $G$ has a cycle double cover. Rotation systems and cubic expansions are as on [Rotation systems and cubic expansion of a loopless multigraph](rotation-systems-and-cubic-expansion.md), and $\Gamma$-flows as on [Nowhere-zero group flows on loopless multigraphs](nowhere-zero-group-flows-on-multigraphs.md). The statement has no separate bridgelessness hypothesis on $G$; its premise is the nowhere-zero $\Gamma$-flow on the cubic expansion.

## Depends on

- [Circuits and double covers of finite loopless multigraphs](loopless-multigraph-circuit-cover.md)
- [Rotation systems and cubic expansion of a loopless multigraph](rotation-systems-and-cubic-expansion.md)
- [Nowhere-zero group flows on loopless multigraphs](nowhere-zero-group-flows-on-multigraphs.md)

## Proof depends on

- [Circuit decomposition of an even edge set](even-edge-set-circuit-decomposition.md): partition each even edge set separately, retaining repeated circuits and distinguishing parallel edges.

## Expansion

- Construct a finite list of even edge sets of $G$ from the given flow on the expansion. Prove that every original edge occurs in exactly two list positions, counting parallel edges separately. Link this construction under **Proof depends on**. Circuit decomposition preserves this count but does not produce the list from the flow.
- Source-check: find settling evidence for the construction, locate the precise flow-existence result in Jaeger's paper and check Oum's restatement.

## Sources

These credits concern the existence of a flow on a bridgeless graph, not the implication from a given flow to a cycle double cover.

- For the existence of a nowhere-zero $(\mathbb{Z}/2\mathbb{Z})^3$-flow on every bridgeless graph: F. Jaeger, *Flows and generalized coloring theorems in graphs*, J. Combin. Theory Ser. B 26 (1979), no. 2, 205–216 (not read; unverified).
- For a statement of Jaeger's theorem: S. Oum, *A proof of the cycle double cover conjecture by OpenAI: An exposition*, unrefereed preprint (2026), version 3, Theorem 9 (not read; unverified).
