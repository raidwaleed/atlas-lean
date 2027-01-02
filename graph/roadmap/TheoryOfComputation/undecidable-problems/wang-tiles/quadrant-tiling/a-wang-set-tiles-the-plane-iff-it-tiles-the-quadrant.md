# A Wang set tiles the plane exactly when it tiles the quadrant

Let $S$ be a finite set of [Wang tiles](../wang-tiles-and-valid-tilings.md), and let $(S,H_S,V_S)$ be the [quadrant tiling instance](quadrant-tiling-problem.md) with the tiles of $S$ as types, where $(s,t)\in H_S$ exactly when $s_E=t_W$ and $(s,t)\in V_S$ exactly when $s_N=t_S$. Then $S$ admits a valid tiling of $\mathbb Z^2$ if and only if $(S,H_S,V_S)$ has a solution $\tau\colon\mathbb N\times\mathbb N\to S$.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [The quadrant tiling problem](quadrant-tiling-problem.md)

## Proof depends on

- [Restriction of a plane tiling](../restrict.md): a valid plane tiling restricted to $\mathbb N\times\mathbb N$ matches along every internal north and east edge.
- [Compactness criterion for Wang tilings](../exists-valid-iff-squares.md): a finite tile set with a valid tiling of every centred square $[-n,n]^2$, matching along the internal edges, has a valid plane tiling.
- Translation by $(n,n)$ maps $[-n,n]^2$ into $\mathbb N\times\mathbb N$ and preserves the adjacency of lattice points (plain text).

## Expansion

- Formalize the equivalence for a fixed Wang set.

## Sources

- The result is derived here.
